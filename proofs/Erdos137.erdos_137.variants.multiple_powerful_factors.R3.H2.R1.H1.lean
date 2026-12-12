import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Pell
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Push

/-
# Many simultaneous Pell divisibilities in a deficient interval

The argument in E137 is independent of the prime number theorem.

* At large height, the product of a bounded even number of entries
  cannot be a square if some entry occurs exactly once. Use an integer
  polynomial approximation to a square root and a sign change.
* A colored graph of squarefree coefficients turns a putative large
  set of smooth rows into a forbidden square product. A logarithmic
  budget then gives a strict majority of rows with a private prime
  of odd valuation at least three. In particular many adjacent pairs
  have two such primes.
* Pass to quotients by divisors d of a fixed squarefree integer. Mark
  the same prime p for a given row x at all scales. At either endpoint
  the marked prime divides the fundamental Pell ordinate unless it
  divides the index of the solution attached to the pair.
* For fixed x, p and orientation, exceptional d form a multiplicative
  Sidon set. Separation of integral quadratic traces forces an exact
  product identity. This bounds the losses when summed over scales.
* A congruence modulo the whole radicand keeps all but a small
  factor of D in the fundamental ordinate. If the index is large
  then D is already small by the growth of Pell solutions.

Uses: #2452654, #2455027, #2477584, #2482545, #2487377, #2489157
on the root problem. The dilation and square-pairing ideas draw on
the first two notes. For the colored walks see also arXiv:2401.11590,
Lemma 2.5. Additional sources are credited inline.

This proves only the first step of this reduction.
-/

/- An interval obstruction for the multiple-prime version of Erdős 137. -/
namespace E137

open Finset UniqueFactorizationMonoid

/-- An exponent-one prime larger than the length is exclusive to its entry. -/
def Witness (n x : ℕ) : Prop :=
  ∃ p : ℕ, n < p ∧ p.Prime ∧ p ∣ x ∧ ¬ p ^ 2 ∣ x

/-- Exact conclusion for one block, in the order of the pinned statement. -/
def Enough (n m k : ℕ) : Prop :=
  ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
    p ∣ ∏ x ∈ Ioc m (m+n), x ∧ ¬ p ^ 2 ∣ ∏ x ∈ Ioc m (m+n), x

/-- The product of a prescribed set of the prime divisors. -/
def part (P : Finset ℕ) (x : ℕ) := ∏ p ∈ P.filter (fun p => p ∣ x), p

lemma part_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (x : ℕ) : 0 < part P x :=
  prod_pos fun p hp => (hP p (mem_filter.mp hp).1).pos

end E137

namespace E137

open Finset UniqueFactorizationMonoid

def medium (t n : ℕ) := n.primesLE.filter (fun p => t < p)

lemma mem_medium {p t n : ℕ} : p ∈ medium t n ↔ p ≤ n ∧ p.Prime ∧ t < p := by
  simp only [medium, mem_filter, Nat.mem_primesLE, and_assoc]

lemma prod_bound {P S : Finset ℕ} {x : ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (h : ∀ p ∈ S, p ∈ P ∧ p ∣ x) : (∏ p ∈ S, p) ≤ part P x := by
  exact Nat.le_of_dvd (part_pos hP x) (prod_dvd_prod_of_subset _ _ (fun p => p)
    fun p hp => mem_filter.mpr (h p hp))

end E137

namespace E137

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.lean#L168-L181 (via LTS Wiki)
lemma unique_multiple {m n p x y : ℕ} (hsize : n ≤ p ∨ m + n < 2 * p)
    (hx : x ∈ Finset.Ioc m (m + n)) (hy : y ∈ Finset.Ioc m (m + n))
    (hpx : p ∣ x) (hpy : p ∣ y) : x = y := by
  have impossible (u v : ℕ) (hu : m < u) (hv : v ≤ m + n) (huv : u < v)
      (hpu : p ∣ u) (hpv : p ∣ v) : False := by
    have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) (Nat.dvd_sub hpv hpu)
    have hlo := Nat.le_of_dvd (by omega : 0 < u) hpu
    omega
  obtain ⟨hxl, hxr⟩ := Finset.mem_Ioc.mp hx
  obtain ⟨hyl, hyr⟩ := Finset.mem_Ioc.mp hy
  rcases lt_trichotomy x y with h | h | h
  · exact (impossible x y hxl hyr h hpx hpy).elim
  · exact h
  · exact (impossible y x hyl hxr h hpy hpx).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.lean#L183-L195 (via LTS Wiki)
lemma transfer_factor {m n p x : ℕ} (hsize : n ≤ p ∨ m + n < 2 * p)
    (hx : x ∈ Finset.Ioc m (m + n)) (hp : p.Prime) (hd : p ∣ x) (hsq : ¬ p ^ 2 ∣ x) :
    p ∣ (∏ y ∈ Finset.Ioc m (m + n), y) ∧ ¬ p ^ 2 ∣ (∏ y ∈ Finset.Ioc m (m + n), y) := by
  let s := Finset.Ioc m (m + n)
  have hrest : ¬ p ∣ ∏ y ∈ s.erase x, y := by
    intro h
    obtain ⟨y, hy, hpy⟩ := (hp.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp h
    obtain ⟨hne, hym⟩ := Finset.mem_erase.mp hy
    exact hne (unique_multiple hsize hym hx hpy hd)
  have hcop := (hp.coprime_iff_not_dvd.mpr hrest).pow_left 2
  change p ∣ (∏ y ∈ s, y) ∧ ¬ p ^ 2 ∣ (∏ y ∈ s, y)
  rw [← Finset.mul_prod_erase s (fun y : ℕ => y) hx]
  exact ⟨dvd_mul_of_dvd_left hd _, fun h => hsq (hcop.dvd_of_dvd_mul_right h)⟩

open Classical in
noncomputable def hits (m n : ℕ) := (Ioc m (m+n)).filter (Witness n)

lemma many_hits {n m k : ℕ} (h : k ≤ (hits m n).card) : Enough n m k := by
  classical
  have hh : ∀ x ∈ hits m n, ∃ p, n < p ∧ Nat.Prime p ∧ p ∣ x ∧ ¬ p^2 ∣ x :=
    fun _ hx => (mem_filter.mp hx).2
  choose! p hp hpr hd hs using hh
  have pc : (hits m n).card = ((hits m n).image p).card := by
    symm
    apply card_image_of_injOn
    intro x hx y hy he
    apply unique_multiple (Or.inl (hp x hx).le) (mem_filter.mp hx).1
      (mem_filter.mp hy).1 (hd x hx)
    rw [he]; exact hd y hy
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq (h.trans_eq pc)
  refine ⟨P,hc,?_⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hP hq)
  exact ⟨hpr x hx,transfer_factor (Or.inl (hp x hx).le) (mem_filter.mp hx).1
    (hpr x hx) (hd x hx) (hs x hx)⟩

def width (m n d : ℕ) := (m+n)/d - m/d

lemma width_lower (m n d : ℕ) : n/d ≤ width m n d := by
  unfold width
  have := Nat.div_add_div_le_add_div (x := m) (y := n) (z := d)
  omega

lemma width_upper (m n d : ℕ) (hd : 0 < d) : width m n d * d ≤ n + d := by
  have h := Nat.div_mul_le_self (m+n) d
  have hm := Nat.lt_mul_div_succ m hd
  rw [mul_add,mul_one,mul_comm d (m/d)] at hm
  unfold width
  rw [Nat.sub_mul]
  omega

lemma width_bounds (m n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    width m n d ≤ n ∧ (width m n d : ℝ) ≤ 2*(n:ℝ)/d := by
  have h := width_upper m n d hd
  have hh : width m n d * d ≤ 2*n := by omega
  constructor
  · have hmn := Nat.div_le_div_right (c := d) (Nat.le_add_right m n)
    have h' := Nat.lt_mul_div_succ m hd
    rw [mul_add,mul_one] at h'
    have h'' := Nat.mul_div_le (m+n) d
    by_contra hb
    have hc : d*(m/d + (n+1)) ≤ d*((m+n)/d) := by
      apply Nat.mul_le_mul_left
      unfold width at hb
      omega
    rw [mul_add,mul_add,mul_one] at hc
    have := Nat.le_mul_of_pos_left n hd
    omega
  · apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr
    exact_mod_cast hh

lemma into_window {m n d x : ℕ} (hd : 0 < d) (hx : x ∈ Ioc m (m+n)) (h : d ∣ x) :
    x/d ∈ Ioc (m/d) (m/d+width m n d) := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hx
  have h3 := Nat.div_le_div_right (c := d) h2
  have h4 : m/d < x/d := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.div_mul_cancel h])
  unfold width
  exact mem_Ioc.mpr ⟨h4,by omega⟩

lemma multiples_card {m n d : ℕ} (hd : 0 < d) :
    ((Ioc m (m+n)).filter (fun x => d ∣ x)).card ≤ width m n d := by
  have h : ((Ioc m (m+n)).filter (fun x => d ∣ x)).card ≤
      (Ioc (m/d) (m/d+width m n d)).card := by
    apply card_le_card_of_injOn (fun x => x/d)
    · intro x hx
      exact into_window hd (mem_filter.mp hx).1 (mem_filter.mp hx).2
    · intro x hx y hy hxy
      change x/d = y/d at hxy
      calc
        x = x/d*d := (Nat.div_mul_cancel (mem_filter.mp hx).2).symm
        _ = y/d*d := by rw [hxy]
        _ = y := Nat.div_mul_cancel (mem_filter.mp hy).2
  simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using h

lemma multiples_real {m n d : ℕ} (hd : 0 < d) :
    (((Ioc m (m+n)).filter (fun x => d ∣ x)).card : ℝ) ≤ n / (d:ℝ) + 1 := by
  apply (Nat.cast_le.mpr (multiples_card hd) : _ ≤ (width m n d : ℝ)).trans
  have h : (0:ℝ) < d := by exact_mod_cast hd
  rw [← div_self h.ne']
  rw [← add_div]
  exact (le_div_iff₀ h).mpr (by exact_mod_cast width_upper m n d hd)

end E137

namespace E137

open Real Finset
open Nat (primesLE)

/- The factorial identities and the first upper bound below use the Mertens
lemmas from the cited Erdős 69 proof and its sources. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos69.erdos_69.R1.H1.R1.H2.R1.H1.lean#L773-L783 (via LTS Wiki)
theorem log_factorial_eq_sum (N : ℕ) :
    log (N.factorial : ℝ) =
      ∑ p ∈ primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos69.erdos_69.R1.H1.R1.H2.R1.H1.lean#L785-L795 (via LTS Wiki)
theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos69.erdos_69.R1.H1.R1.H2.R1.H1.lean#L797-L803 (via LTS Wiki)
theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos69.erdos_69.R1.H1.R1.H2.R1.H1.lean#L805-L810 (via LTS Wiki)
theorem log_factorial_le (N : ℕ) : log (N.factorial : ℝ) ≤ N * log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← log_pow]
  apply log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos69.erdos_69.R1.H1.R1.H2.R1.H1.lean#L812-L820 (via LTS Wiki)
theorem log_factorial_ge (N : ℕ) : N * log N - N ≤ log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := log_le_log (by positivity) h
  rw [log_exp, log_div hNp.ne' hf.ne', log_pow] at h2
  linarith

lemma theta_bound (n : ℕ) :
    (∑ p ∈ n.primesLE, log p) ≤ (n:ℝ) * log 4 := by
  have ht := primorial_le_four_pow n
  have hg := log_le_log (by exact_mod_cast primorial_pos n : (0:ℝ) < primorial n)
    (show (primorial n : ℝ) ≤ (4:ℝ)^n by exact_mod_cast ht)
  rw [primorial_eq_prod_primesLE, Nat.cast_prod, log_prod, log_pow] at hg
  · exact hg
  · exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos69.erdos_69.R1.H1.R1.H2.R1.H1.lean#L853-L880 (via LTS Wiki)
-- Adapted to use the elementary primorial inequality directly.
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ primesLE N, log p / p ≤ log N + log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, sum_empty, Nat.cast_zero, log_zero, zero_add]
    exact log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ primesLE N, log p * ((N : ℝ) / p - 1) ≤ log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ primesLE N, log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ primesLE N, log p / p - (∑ p ∈ primesLE N, log p) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hth := theta_bound N
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ primesLE N, log p / p ≤ N * (log N + log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

lemma sum_log_div_lower {n : ℕ} (hn : 0 < n) :
    log n - 1 ≤ 2 * ∑ p ∈ n.primesLE, log p / p := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hnr
  calc
    (n:ℝ) * (log n - 1) = n*log n - n := by ring
    _ ≤ log (n.factorial:ℝ) := log_factorial_ge n
    _ ≤ _ := by
      rw [log_factorial_eq_sum, ← mul_assoc, mul_sum]
      apply sum_le_sum
      intro p hp
      have hp' := Nat.prime_of_mem_primesLE hp
      have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have hf : (n.factorial.factorization p : ℝ) ≤ (n:ℝ)/((p-1:ℕ):ℝ) :=
        (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hp' n)).trans Nat.cast_div_le
      rw [Nat.cast_sub hp'.one_lt.le, Nat.cast_one] at hf
      have he : (n.factorial.factorization p : ℝ) ≤ (n:ℝ)*2/p := by
        apply hf.trans
        rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) (by linarith : 0 < (p:ℝ))]
        nlinarith
      exact (mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)).trans_eq (by ring)

lemma medium_budget {n t : ℕ} (ht : 0 < t) (htn : t ≤ n) :
    (∑ p ∈ medium t n, log p / (p:ℝ)) ≤ log n + log 4 - (log t - 1)/2 := by
  have hcut : (n.primesLE.filter fun p => ¬ t < p) = t.primesLE := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,hp⟩,htp⟩
      exact ⟨le_of_not_gt htp,hp⟩
    · rintro ⟨hpt,hp⟩
      exact ⟨⟨hpt.trans htn,hp⟩,not_lt.mpr hpt⟩
  have h := sum_filter_add_sum_filter_not n.primesLE (fun p => t < p)
    (fun p => log p / (p:ℝ))
  rw [hcut] at h
  unfold medium
  linarith [sum_log_div_lower ht, sum_log_div_le_nat n]

end E137

namespace E137

open Real Finset

noncomputable def piece (p x : ℕ) : ℝ := if p ∣ x then log p else 0

lemma log_part {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (x : ℕ) :
    log (part P x) = ∑ p ∈ P, piece p x := by
  unfold part
  rw [Nat.cast_prod,log_prod,sum_filter]
  · rfl
  · intro p h
    exact_mod_cast (hp p (mem_filter.mp h).1).ne_zero

lemma sum_cond {s : Finset ℕ} (f : ℕ → Prop) [DecidablePred f] (c : ℝ) :
    (∑ x ∈ s, if f x then c else 0) = ((s.filter f).card : ℝ) * c := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]

lemma log_part_avg (m n t : ℕ) (ht : 0 < t) (htn : t ≤ n) :
    (∑ x ∈ Ioc m (m+n), log (part (medium t n) x)) ≤
      (n:ℝ) * (log n + 2 * log 4 - (log t - 1)/2) := by
  have hp : ∀ p ∈ medium t n, Nat.Prime p := fun p h => (mem_medium.mp h).2.1
  simp_rw [log_part hp]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ medium t n, ((n:ℝ) * (log p / p) + log p) := by
      apply sum_le_sum
      intro p h
      unfold piece
      rw [sum_cond]
      exact (mul_le_mul_of_nonneg_right (multiples_real (m := m) (n := n) (hp p h).pos)
        (log_natCast_nonneg p)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      have hth : (∑ p ∈ medium t n, log p) ≤ (n:ℝ)*log 4 :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p _ _ => log_natCast_nonneg p)).trans (theta_bound n)
      exact (add_le_add (mul_le_mul_of_nonneg_left (medium_budget ht htn)
        (Nat.cast_nonneg n)) hth).trans_eq (by ring)

end E137

namespace E137

open Real Finset Filter

lemma scale_exists {A M n : ℕ} (hA : 0 < A) (hn : M^A ≤ n) (hM : 2^A ≤ M) :
    ∃ T : ℕ, M ≤ T ∧ T^A ≤ n ∧ n ≤ T^(A+1) := by
  let P := fun i : ℕ => i^A ≤ n
  let T := Nat.findGreatest P n
  have hMn := (Nat.le_self_pow hA.ne' M).trans hn
  have hlo : M ≤ T := Nat.le_findGreatest (P := P) hMn hn
  have htp : 0 < T := (show 0 < 2^A by positivity).trans_le (hM.trans hlo)
  have hmax : n < (T+1)^A := by
    by_contra hb
    have h := le_of_not_gt hb
    have he := (Nat.le_self_pow hA.ne' (T+1)).trans h
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self T) he h
  refine ⟨T,hlo,Nat.findGreatest_spec (P := P) hMn hn,?_⟩
  calc
    _ ≤ (T+1)^A := hmax.le
    _ ≤ (T*2)^A := Nat.pow_le_pow_left (by omega) _
    _ = T^A * 2^A := mul_pow _ _ _
    _ ≤ T^A * T := Nat.mul_le_mul_left _ (hM.trans hlo)
    _ = _ := (pow_succ _ _).symm

lemma log_large {T : ℕ} (ht : 64 ≤ T) : 2 * log 4 + 1 ≤ log T := by
  have hh := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have h4 : log 4 = 2 * log 2 := by
    have h := log_pow (2:ℝ) 2
    norm_num at h
    exact h
  have h64 : log 64 = 3 * log 4 := by
    have h := log_pow (4:ℝ) 3
    norm_num at h
    exact h
  have hT : (64:ℝ) ≤ T := by exact_mod_cast ht
  apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 64) hT)
  norm_num at hh
  linarith

end E137

namespace E137

open Pell Pell.Solution₁

variable {d e : ℤ}

lemma pell_rec (a : Solution₁ d) (k : ℕ) :
    (a^(k+2)).x = 2*a.x*(a^(k+1)).x - (a^k).x := by
  rw [pow_succ,pow_succ,x_mul,x_mul,y_mul]
  have h := a.prop
  have h2 := congrArg (fun z : ℤ => (a^k).x*z) h
  linarith only [h2]

lemma pell_monotone {a : Solution₁ d} (ha : 1 < a.x) (k : ℕ) :
    1 ≤ (a^k).x ∧ (a^k).x < (a^(k+1)).x := by
  induction k with
  | zero => simp [ha]
  | succ k ih =>
    rw [pell_rec]
    obtain ⟨hl,hu⟩ := ih
    have hh := mul_le_mul_of_nonneg_right ha.le (show 0 ≤ (a^(k+1)).x by omega)
    constructor <;> linarith

end E137

namespace E137

open Pell Pell.Solution₁

/-- At each prime of the radicand the second coordinate of a power
has an additional factor from the exponent. -/
lemma pell_mod {d p : ℤ} (a : Solution₁ d) (hd : p ∣ d) (k : ℕ) :
    (a^k).x ≡ a.x^k [ZMOD p] ∧ (a^k).y*a.x ≡ (k:ℤ)*a.x^k*a.y [ZMOD p] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,x_mul,y_mul]
    constructor
    · have h := (ih.1.mul_right a.x).add
        ((Int.modEq_zero_iff_dvd.mpr hd).mul_right ((a^k).y * a.y))
      simpa only [zero_mul,add_zero] using h
    · calc
        _ = (a^k).x*(a.y*a.x) + ((a^k).y*a.x)*a.x := by ring
        _ ≡ a.x^k*(a.y*a.x) + ((k:ℤ)*a.x^k*a.y)*a.x [ZMOD p] :=
          (ih.1.mul_right _).add (ih.2.mul_right _)
        _ = _ := by push_cast; ring

lemma pell_dvd {p : ℕ} (hp : p.Prime) {d : ℤ} (a : Solution₁ d)
    (hd : (p:ℤ) ∣ d) {k : ℕ} (hy : (p:ℤ) ∣ (a^k).y) :
    p ∣ k ∨ (p:ℤ) ∣ a.y := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have h := (pell_mod a hd k).2.dvd_iff.mp (dvd_mul_of_dvd_left hy a.x)
  rcases hp'.dvd_or_dvd h with h | h
  · rcases hp'.dvd_or_dvd h with h | h
    · exact Or.inl (Int.natCast_dvd_natCast.mp h)
    · apply False.elim
      apply hp'.not_dvd_one
      rw [← a.prop]
      exact dvd_sub (dvd_pow (hp'.dvd_of_dvd_pow h) (by decide : 2 ≠ 0))
        (dvd_mul_of_dvd_left hd _)
  · exact Or.inr h

/-- A positive consecutive pair x,x+1 with specified squarefree
coefficients produces a canonical integral Pell solution. -/
lemma pell_pair {x c d a b : ℕ} (hx : 0 < x)
    (hx1 : x = c*a^2) (hx2 : x+1 = d*b^2)
    (hc : Squarefree c) (hd : Squarefree d) :
    Squarefree (c*d) ∧ ∃ f : Solution₁ ((c*d : ℕ):ℤ), IsFundamental f ∧
      ∃ k : ℕ, 0 < k ∧ (f^k).x = 2*(x:ℤ)+1 ∧ (f^k).y = 2*(a:ℤ)*b := by
  have h1 : c ∣ x := ⟨_,hx1⟩
  have h2 : d ∣ x+1 := ⟨_,hx2⟩
  have hcop : c.Coprime d := by
    apply Nat.coprime_of_dvd
    intro p hp h g
    have := Nat.dvd_sub (g.trans h2) (h.trans h1)
    exact hp.not_dvd_one (by simpa using this)
  refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hc,hd⟩,?_⟩
  have hprod : (x:ℤ) * (x+1) = ((c*d:ℕ):ℤ) * ((a:ℤ)*b)^2 := by
    have he : x*(x+1) = c*d*(a*b)^2 := calc
      _ = c*a^2*(d*b^2) := congrArg₂ (· * ·) hx1 hx2
      _ = _ := by ring
    exact_mod_cast he
  let f : Solution₁ ((c*d:ℕ):ℤ) := Solution₁.mk (2*(x:ℤ)+1) (2*(a:ℤ)*b)
    (by linarith only [hprod])
  have fx : 1 < f.x := by
    change 1 < 2*(x:ℤ)+1
    omega
  have fy : 0 ≤ f.y := by
    change 0 ≤ 2*(a:ℤ)*b
    positivity
  obtain ⟨g,hg⟩ := IsFundamental.exists_of_not_isSquare
    (d_pos_of_one_lt_x fx) (d_nonsquare_of_one_lt_x fx)
  obtain ⟨k,hk⟩ := hg.eq_pow_of_nonneg (by omega : 0 < f.x) fy
  have kp : 0 < k := by
    by_contra hb
    have he : k = 0 := by omega
    rw [hk,he,pow_zero,x_one] at fx
    omega
  exact ⟨g,hg,k,kp,by rw [← hk]; rfl,by rw [← hk]; rfl⟩

end E137

namespace E137

open Finset UniqueFactorizationMonoid

/-- Only the primes of the squarefree coefficient below the block
length can be absent from the square root, unless there is a witness. -/
lemma coeff_div {n x c a : ℕ} (hx : 0 < x) (he : x = c*a^2)
    (hs : Squarefree c) (hw : ¬ Witness n x) :
    c ∣ part n.primesLE x * a := by
  let L := part n.primesLE x
  have ha : 0 < a := by
    by_contra hb
    have h : a = 0 := by omega
    rw [he,h] at hx
    simp at hx
  have hL : 0 < L := part_pos (fun _ hp => Nat.prime_of_mem_primesLE hp) x
  have hcx : c ∣ x := ⟨_,he⟩
  have hdiv : c ∣ L*a := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    apply (Nat.prod_primeFactors_dvd_iff (by positivity : L*a ≠ 0)).mpr
    intro p hp
    obtain ⟨hpr,hpc,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hpr,?_,by positivity⟩
    by_cases h : p ≤ n
    · have hpm : p ∈ n.primesLE.filter (fun q => q ∣ x) :=
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h,hpr⟩,hpc.trans hcx⟩
      exact dvd_mul_of_dvd_left (dvd_prod_of_mem id hpm) _
    · apply dvd_mul_of_dvd_right
      by_contra hh
      have hpx : p^2 ∣ x := by
        by_contra hb
        exact hw ⟨p,by omega,hpr,hpc.trans hcx,hb⟩
      rw [he] at hpx
      have hcop := ((hpr.coprime_iff_not_dvd.mpr hh).pow_left 2).pow_right 2
      exact (Nat.squarefree_iff_prime_squarefree.mp hs p hpr)
        (by simpa only [sq] using hcop.dvd_of_dvd_mul_right hpx)
  exact hdiv

lemma coeff_cube {n x c a : ℕ} (hx : 0 < x) (he : x = c*a^2)
    (hs : Squarefree c) (hw : ¬ Witness n x) :
    c^3 ≤ (part n.primesLE x)^2 * x := by
  let L := part n.primesLE x
  have ha : 0 < a := by
    by_contra hb
    have h : a = 0 := by omega
    rw [he,h] at hx
    simp at hx
  have hL : 0 < L := part_pos (fun _ hp => Nat.prime_of_mem_primesLE hp) x
  have hdiv : c ∣ L*a := coeff_div hx he hs hw
  calc
    _ = c^2*c := by ring
    _ ≤ (L*a)^2*c := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) hdiv) 2)
    _ = L^2*x := by
      conv_rhs => rw [he]
      ring

def Controlled (n H x : ℕ) : Prop :=
  ¬ Witness n x ∧ part n.primesLE x ≤ n^H

lemma coeff_control {x n c a H : ℕ} (hx : 0 < x) (he : x = c*a^2)
    (hs : Squarefree c) (h : Controlled n H x) :
    c^3 ≤ n^(2*H) * x := by
  rw [mul_comm 2 H,pow_mul]
  exact (coeff_cube hx he hs h.1).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.2 2))

end E137

namespace E137

open Real Finset Filter

open Classical in
noncomputable def highPart (m n H : ℕ) :=
  (Ioc m (m+n)).filter (fun x => n^H < part n.primesLE x)

open Classical in
noncomputable def excluded (m n H : ℕ) := highPart m n H ∪ hits m n

lemma cost_high {n : ℕ} (m H : ℕ) (hn : 64 ≤ n) :
    H * (highPart m n H).card ≤ 2*n := by
  have hn0 : 1 < n := by omega
  have hln : 0 < log n := log_pos (by exact_mod_cast hn0)
  have he : medium 1 n = n.primesLE := by
    ext p
    rw [mem_medium,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,h.2.one_lt⟩⟩
  have hlim := log_part_avg m n 1 (by decide) (by omega)
  rw [he,Nat.cast_one,log_one] at hlim
  have hlog := log_large hn
  have ha : ((highPart m n H).card : ℝ) * ((H:ℝ)*log n) ≤ 2*(n:ℝ)*log n := by
    calc
      _ = ∑ _x ∈ highPart m n H, (H:ℝ)*log n := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ highPart m n H, log (part n.primesLE x) := by
        apply sum_le_sum
        intro x h
        have hpp : n^H ≤ part n.primesLE x := (mem_filter.mp h).2.le
        rw [← log_pow]
        apply log_le_log (by positivity)
        exact_mod_cast hpp
      _ ≤ ∑ x ∈ Ioc m (m+n), log (part n.primesLE x) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => log_natCast_nonneg _)
      _ ≤ _ := hlim.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hb : (H:ℝ)*(highPart m n H).card ≤ 2*(n:ℝ) := by
    apply le_of_mul_le_mul_right _ hln
    exact (by rw [mul_comm (H:ℝ),mul_assoc]; exact ha)
  exact_mod_cast hb

lemma controlled_of_mem {m n x H : ℕ} (hx : x ∈ Ioc m (m+n))
    (h : x ∉ excluded m n H) : Controlled n H x := by
  classical
  exact ⟨fun hw => h (mem_union_right _ (mem_filter.mpr ⟨hx,hw⟩)),
    le_of_not_gt fun hg => h (mem_union_left _ (mem_filter.mpr ⟨hx,hg⟩))⟩

end E137

namespace E137

/- A short integer polynomial is represented as a function, with a
certificate for the number of coefficients and their sizes. -/
def BoundedPoly (B : ℤ) : ℕ → (ℤ → ℤ) → Prop
  | 0, f => ∀ x, f x = 0
  | k+1, f => ∃ (a : ℤ) (g : ℤ → ℤ), |a| ≤ B ∧ BoundedPoly B k g ∧
      ∀ x, f x = a*x^k + g x

namespace BoundedPoly
variable {B C : ℤ} {k l : ℕ} {f g : ℤ → ℤ}

lemma zero (k : ℕ) (hb : 0 ≤ B) : BoundedPoly B k (fun _ => 0) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => exact ⟨0,_,by simpa using hb,ih,by simp⟩

lemma widen (h : BoundedPoly B k f) (hbc : B ≤ C) : BoundedPoly C k f := by
  induction k generalizing f with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a,g,ha,hg,he⟩ := h
    exact ⟨a,g,ha.trans hbc,ih hg,he⟩

lemma extend (h : BoundedPoly B k f) (hb : 0 ≤ B) (hkl : k ≤ l) : BoundedPoly B l f := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact ⟨0,_,by simpa using hb,ih,by simp⟩

lemma term {a : ℤ} (ha : |a| ≤ B) (k : ℕ) :
    BoundedPoly B (k+1) (fun x => a*x^k) :=
  ⟨a,_,ha,zero k ((abs_nonneg _).trans ha),by simp⟩

lemma add (h : BoundedPoly B k f) (h' : BoundedPoly C k g) :
    BoundedPoly (B+C) k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero =>
    intro x
    simp [h x,h' x]
  | succ k ih =>
    obtain ⟨a,u,ha,hu,he⟩ := h
    obtain ⟨b,v,hb,hv,he'⟩ := h'
    refine ⟨a+b,_,(abs_add_le a b).trans (add_le_add ha hb),ih hu hv,?_⟩
    intro x
    simp only [he,he']
    ring

lemma sub (h : BoundedPoly B k f) (h' : BoundedPoly C k g) :
    BoundedPoly (B+C) k (fun x => f x - g x) := by
  induction k generalizing f g with
  | zero =>
    intro x
    simp [h x,h' x]
  | succ k ih =>
    obtain ⟨a,u,ha,hu,he⟩ := h
    obtain ⟨b,v,hb,hv,he'⟩ := h'
    refine ⟨a-b,_,(abs_sub a b).trans (add_le_add ha hb),ih hu hv,?_⟩
    intro x
    simp only [he,he']
    ring

lemma scale (h : BoundedPoly B k f) (b : ℤ) :
    BoundedPoly (|b| * B) k (fun x => b*f x) := by
  induction k generalizing f with
  | zero =>
    intro x
    simp [h x]
  | succ k ih =>
    obtain ⟨a,u,ha,hu,he⟩ := h
    refine ⟨b*a,_,by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _),ih hu,?_⟩
    intro x
    simp only [he]
    ring

lemma shift (h : BoundedPoly B k f) (hb : 0 ≤ B) (l : ℕ) :
    BoundedPoly B (k+l) (fun x => x^l*f x) := by
  induction k generalizing f with
  | zero =>
    have he : (fun x => x^l*f x) = fun _ => (0:ℤ) := by funext x; simp [h x]
    rw [he]
    exact zero _ hb
  | succ k ih =>
    obtain ⟨a,u,ha,hu,he⟩ := h
    rw [Nat.succ_add]
    refine ⟨a,_,ha,ih hu,?_⟩
    intro x
    simp only [he,pow_add]
    ring

lemma eval_bound (h : BoundedPoly B k f) (hb : 0 ≤ B) {t : ℤ} (ht : 2 ≤ t) :
    |f t| * t ≤ 2*B*t^k := by
  have ht0 : 0 < t := by omega
  induction k generalizing f with
  | zero => simp [h t]; omega
  | succ k ih =>
    obtain ⟨a,g,ha,hg,he⟩ := h
    have hg' := ih hg
    have hgt : |g t| ≤ B*t^k := by
      have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg (g t))
      linarith
    have ha' : |a*t^k| ≤ B*t^k := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^k)]
      exact mul_le_mul_of_nonneg_right ha (by positivity)
    rw [he,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      ((add_le_add ha' hgt).trans_eq (by ring))) ht0.le

lemma zero_of_eval (h : BoundedPoly B k f) (hb : 0 ≤ B)
    {t : ℤ} (ht : 2 ≤ t) (hbig : 2*B < t) (he : f t = 0) : ∀ x, f x = 0 := by
  have ht0 : 0 < t := by omega
  induction k generalizing f with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a,g,ha,hg,heq⟩ := h
    have he' : g t = -(a*t^k) := by rw [heq] at he; omega
    have hlow := hg.eval_bound hb ht
    rw [he',abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^k)] at hlow
    have hz : a = 0 := by
      by_contra hh
      have h1 : 1 ≤ |a| := by have := abs_pos.mpr hh; omega
      have hi := mul_lt_mul_of_pos_right hbig (by positivity : 0 < t^k)
      have hj := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ t^k*t)
      linarith
    have hh := ih hg (by simp [hz] at he'; exact he')
    intro x
    rw [heq,hz,hh]
    ring

end BoundedPoly
end E137

namespace E137

def depthBound : ℕ → ℕ → ℕ
  | 0, e => e
  | k+1, e => depthBound k (2*e+1)

/-- Successively eliminate all coefficients of degree at least h in
the remainder. The corrections to the monic square root are even. -/
lemma eliminate {h k e : ℕ} {N : ℤ} (hN : 8 ≤ N) (hk : k ≤ h)
    {S R : ℤ → ℤ} (hs : BoundedPoly (N^e) h S) (hr : BoundedPoly (N^e) (h+k) R) :
    ∃ U V : ℤ → ℤ, BoundedPoly (N^(depthBound k e)) h U ∧
      BoundedPoly (N^(depthBound k e)) h V ∧
      ∀ t : ℤ, (t^h+2*S t)^2 + 4*R t = (t^h+2*U t)^2 + 4*V t := by
  have hn : 0 < N := by omega
  induction k generalizing e S R with
  | zero => exact ⟨S,R,hs,hr,fun _ => rfl⟩
  | succ k ih =>
    rw [Nat.add_succ] at hr
    obtain ⟨a,g,ha,hg,he⟩ := hr
    let B := N^e
    have hb : 1 ≤ B := one_le_pow₀ (by omega : 1 ≤ N)
    have h0 : 0 ≤ B := by omega
    have hB : 4*B^2 ≤ N^(2*e+1) := by
      rw [pow_succ N,mul_comm 2 e,pow_mul,mul_comm (4:ℤ)]
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have hu : BoundedPoly (N^(2*e+1)) h (fun t => S t + a*t^k) := by
      apply (hs.add ((BoundedPoly.term ha k).extend h0 hk)).widen
      exact (show B+B ≤ 4*B^2 by nlinarith).trans hB
    have h1 : BoundedPoly (2*B^2) (h+k) (fun t => 2*a*(t^k*S t)) := by
      apply ((hs.shift h0 k).scale (2*a)).widen
      rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
      change 2 * |a| * B ≤ 2*B^2
      have hh := mul_le_mul_of_nonneg_right ha h0
      change |a| * B ≤ B*B at hh
      linarith
    have h2 : BoundedPoly (B^2) (h+k) (fun t => a^2*t^(2*k)) := by
      apply (BoundedPoly.term (a := a^2) (B := B^2) _ (2*k)).extend
        (sq_nonneg _) (by omega)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ha _
    have hv : BoundedPoly (N^(2*e+1)) (h+k)
        (fun t => g t - 2*a*(t^k*S t) - a^2*t^(2*k)) := by
      apply ((hg.sub h1).sub h2).widen
      exact (show B + 2*B^2 + B^2 ≤ 4*B^2 by nlinarith).trans hB
    obtain ⟨U,V,hU,hV,hUV⟩ := ih (by omega) hu hv
    refine ⟨U,V,hU,hV,?_⟩
    intro t
    rw [← hUV t,he,pow_add,mul_comm 2 k,pow_mul]
    ring

lemma shifted_product {N : ℤ} (hN : 8 ≤ N) (l : List ℤ) (hl : ∀ a ∈ l, |a| ≤ N) :
    ∃ R : ℤ → ℤ, BoundedPoly (N^(2*l.length)) l.length R ∧
      ∀ t, ((l.map fun a => t+4*a).prod) = t^l.length + 4*R t := by
  have hpos : 0 < N := by omega
  induction l with
  | nil => exact ⟨fun _ => 0,fun _ => rfl,by simp⟩
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    obtain ⟨R,hr,he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    let e := 2*l.length
    let B := N^e
    have hB : 1 ≤ B := one_le_pow₀ (by omega : 1 ≤ N)
    have h1 := hr.shift (by positivity) 1
    have h2 := (hr.scale (4*a)).extend (l := l.length+1) (by positivity) (by omega)
    have h3 := BoundedPoly.term ha l.length
    refine ⟨_,((h1.add h2).add h3).widen ?_,?_⟩
    · rw [List.length_cons, mul_add, mul_one, pow_add,abs_mul,
        abs_of_nonneg (by decide : (0:ℤ) ≤ 4)]
      change B + 4 * |a| * B + N ≤ B * N^2
      have hB' : 0 ≤ B := by omega
      have h4 := mul_le_mul_of_nonneg_right ha hB'
      have h5 := mul_le_mul_of_nonneg_left hB hpos.le
      have h6 := mul_le_mul_of_nonneg_left (show 1+5*N ≤ N^2 by nlinarith) hB'
      linarith
    · intro t
      simp only [List.map_cons,List.prod_cons,List.length_cons,he,pow_succ]
      ring

end E137

namespace E137

lemma force_zero {h : ℕ} {S R : ℤ → ℤ} {B t y : ℤ}
    (hb : 0 ≤ B) (ht : 2 ≤ t) (hbig : 32*B < t)
    (hs : BoundedPoly B h S) (hr : BoundedPoly B h R)
    (hy : 0 ≤ y) (he : y^2 = (t^h+2*S t)^2 + 4*R t) :
    ∀ x, R x = 0 := by
  have ht0 : 0 < t := by omega
  have hsmall {f} (hh : BoundedPoly B h f) : 16 * |f t| < t^h := by
    apply lt_of_mul_lt_mul_right _ ht0.le
    have := mul_lt_mul_of_pos_right hbig (by positivity : 0 < t^h)
    linarith only [this,hh.eval_bound hb ht]
  have hS := hsmall hs
  have hR := hsmall hr
  apply hr.zero_of_eval hb ht (by omega)
  let W := t^h+2*S t
  change y^2 = W^2 + 4*R t at he
  by_cases hw : y = W
  · rw [hw] at he
    omega
  have hp : 1 ≤ |y-W| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hw)
    omega
  have hsa := neg_le_abs (S t)
  have hra := abs_nonneg (R t)
  have hlow : 4 * |R t| < W := by unfold W; omega
  have hhigh : y+W ≤ 4 * |R t| := calc
    _ ≤ |y-W| * (y+W) := le_mul_of_one_le_left (by omega) hp
    _ = |(y-W)*(y+W)| := by rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ y+W)]
    _ = |4*R t| := by rw [show (y-W)*(y+W) = 4*R t by linarith]
    _ = _ := by rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 4)]
  omega

/-- Beyond a degree-dependent height, being a square at one large integer
already forces the entire shifted product to take square values. -/
lemma square_rigidity {N t y : ℤ} {h : ℕ} (hN : 8 ≤ N) (l : List ℤ)
    (hl : ∀ a ∈ l, |a| ≤ N) (hlen : l.length = 2*h)
    (ht : 32*N^(depthBound h (2*(2*h))) < t)
    (hy : 0 ≤ y) (he : (l.map (fun a => t+4*a)).prod = y^2) :
    ∀ x : ℤ, 0 ≤ (l.map (fun a => x+4*a)).prod := by
  have hn : 0 < N := by omega
  obtain ⟨R,hR,heq⟩ := shifted_product hN l hl
  rw [hlen] at hR heq
  have hp : 1 ≤ N^(depthBound h (2*(2*h))) := one_le_pow₀ (by omega)
  let e := 2*(2*h)
  have hr : BoundedPoly (N^e) (h+h) R := by rw [← two_mul]; exact hR
  obtain ⟨U,V,hU,hV,hUV⟩ := eliminate hN (le_refl h)
    (BoundedPoly.zero h (by positivity : 0 ≤ N^e)) hr
  have hfun (u : ℤ) : (l.map fun a => u+4*a).prod = (u^h+2*U u)^2 + 4*V u := by
    rw [heq, ← hUV u, mul_comm 2 h, pow_mul]
    ring
  have ht2 : 2 ≤ t := by omega
  have hv := force_zero (by positivity) ht2 ht hU hV hy (he.symm.trans (hfun t))
  intro x
  rw [hfun,hv]
  simpa using sq_nonneg (x^h+2*U x)

/-- A root occurring just once causes a sign change between the two
integers adjacent to it. -/
lemma sign_change (l : List ℕ) {x : ℕ} (h : l.count x = 1) :
    (l.map (fun y : ℕ => (4*((y:ℤ)-x)-1)*(4*((y:ℤ)-x)+1))).prod < 0 := by
  let f := fun y : ℕ => (4*((y:ℤ)-x)-1)*(4*((y:ℤ)-x)+1)
  have hf (y : ℕ) (hy : y ≠ x) : 0 < f y := by
    unfold f
    rcases lt_or_gt_of_ne hy with h | h
    · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact mul_pos (by omega) (by omega)
  change (l.map f).prod < 0
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.map_cons,List.prod_cons]
    by_cases he : y = x
    · subst y
      have hh : x ∉ l := by
        rw [List.count_cons_self] at h
        exact List.count_eq_zero.mp (by omega)
      have hneg : f x < 0 := by simp [f]
      apply mul_neg_of_neg_of_pos hneg
      apply List.prod_pos
      intro b hb
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      exact hf z (fun he => hh (he ▸ hz))
    · rw [List.count_cons_of_ne he] at h
      exact mul_neg_of_pos_of_neg (hf y he) (ih h)

open Finset

/-- A high block admits no short even square product in which some
entry is used once. Other entries may repeat. -/
def Free (W : Finset ℕ) (L : ℕ) : Prop :=
  ∀ (l : List ℕ) (h : ℕ), l.length = 2*h → h ≤ L →
    (∀ y ∈ l, y ∈ W) → (∃ x, l.count x = 1) → (∃ z, l.prod = z^2) → False

def highExponent (L : ℕ) :=
  6 + 4*((range (L+1)).sup (fun h => depthBound h (2*(2*h))))

lemma free_block {n m L : ℕ} (hn : 2 ≤ n) (hm : n^(highExponent L) ≤ m) :
    Free (Ioc m (m+n)) L := by
  rintro l h hlen hh hl ⟨x,hx⟩ ⟨z,hz⟩
  let N := 8*(n:ℤ)
  let t := 4*(m:ℤ)
  let A := fun y : ℕ => (y:ℤ)-m
  let E := depthBound h (2*(2*h))
  have hN : 8 ≤ N := by unfold N; omega
  have ht : 32*N^E < t := by
    have hu : 6+4*E ≤ highExponent L := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (le_sup (f := fun h => depthBound h (2*(2*h)))
        (mem_range.mpr (show h < L+1 by omega)))) _
    have hpos : 0 < n := by omega
    have hb : 8*n ≤ n^4 := by
      rw [show (4:ℕ) = 3+1 by rfl, pow_succ n 3]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 3)
    have h6 : 32 < n^6 := lt_of_lt_of_le (by decide : 32 < 2^6)
      (Nat.pow_le_pow_left hn 6)
    have he : 32*(8*n)^E < m := calc
      _ < n^6*(8*n)^E := Nat.mul_lt_mul_of_pos_right h6 (by positivity)
      _ ≤ n^6*(n^4)^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb E)
      _ = n^(6+4*E) := by rw [pow_add,pow_mul]
      _ ≤ _ := (Nat.pow_le_pow_right hpos hu).trans hm
    have he' : (32:ℤ)*N^E < m := by unfold N; exact_mod_cast he
    unfold t
    omega
  have hsize : ∀ a ∈ l.map A, |a| ≤ N := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (hl y hy)
    unfold A N
    exact abs_le.mpr ⟨by omega,by omega⟩
  have he : ((l.map A).map (fun a => t+4*a)).prod = ((4:ℤ)^h*z)^2 := by
    rw [List.map_map]
    have eq : (fun a => t+4*a) ∘ A = fun y : ℕ => 4*(y:ℤ) := by
      funext y
      simp only [Function.comp_apply,A,t]
      ring
    rw [eq,List.prod_map_mul,← Nat.cast_list_prod,hz]
    have hc : (l.map (fun _ => (4:ℤ))).prod = (4:ℤ)^l.length := by
      change (l.map (Function.const ℕ (4:ℤ))).prod = _
      rw [List.map_const,List.prod_replicate]
    rw [hc,hlen,mul_comm 2 h,pow_mul,mul_pow,Nat.cast_pow]
  have hnon := square_rigidity hN (l.map A) hsize (by rwa [List.length_map]) ht
    (by positivity : 0 ≤ (4:ℤ)^h*z) he
  have hneg := sign_change l hx
  rw [List.prod_map_mul] at hneg
  have hh1 (b : ℤ) :
      0 ≤ (l.map (fun y : ℕ => 4*((y:ℤ)-x)+b)).prod := by
    have ha := hnon (4*((m:ℤ)-x)+b)
    rw [List.map_map] at ha
    have eq : (fun a => 4*((m:ℤ)-x)+b+4*a) ∘ A = fun y : ℕ => 4*((y:ℤ)-x)+b := by
      funext y
      simp only [Function.comp_apply,A]
      ring
    rwa [eq] at ha
  have hleft := hh1 (-1)
  simp only [← sub_eq_add_neg] at hleft
  exact (not_lt.mpr (mul_nonneg hleft (hh1 1))) hneg

end E137

namespace E137

open Finset

/-- A directed edge represents two different rows whose product is a
square times the product of the endpoint weights. Color zero denotes
an unmarked row. -/
def Link (W : Finset ℕ) (tag : ℕ → ℕ) (v w c : ℕ) : Prop :=
  c ≠ 0 ∧ ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ tag x = c ∧ (tag y = 0 ∨ tag y = c) ∧
    ∃ z : ℕ, x*y = v*w*z^2

lemma Link.symm {W : Finset ℕ} {tag : ℕ → ℕ} {v w c : ℕ}
    (h : Link W tag v w c) : Link W tag w v c := by
  obtain ⟨hc,x,hx,y,hy,hxy,ht,hu,z,he⟩ := h
  exact ⟨hc,x,hx,y,hy,hxy,ht,hu,z,by rw [mul_comm w]; exact he⟩

/-- Data carried along a walk with no repeated color. Each visited
color marks some row used exactly once. -/
def Trace (W : Finset ℕ) (tag : ℕ → ℕ) (root v j : ℕ) (C : Finset ℕ) : Prop :=
  C.card = j ∧ 0 ∉ C ∧ ∃ l : List ℕ, l.length = 2*j ∧
    (∀ y ∈ l, y ∈ W ∧ (tag y = 0 ∨ tag y ∈ C)) ∧
    (∀ c ∈ C, ∃ x, tag x = c ∧ l.count x = 1) ∧
    ∃ z : ℕ, l.prod * root = v * z^2

namespace Trace

variable {W : Finset ℕ} {tag : ℕ → ℕ} {root v w c j k : ℕ} {A B : Finset ℕ}

lemma start (W : Finset ℕ) (tag : ℕ → ℕ) (root : ℕ) :
    Trace W tag root root 0 ∅ := by
  refine ⟨by simp,by simp,[],by simp,by simp,by simp,1,by simp⟩

lemma advance (h : Trace W tag root v j A) (he : Link W tag v w c) (hc : c ∉ A) :
    Trace W tag root w (j+1) (insert c A) := by
  obtain ⟨ha,hzero,l,hl,hr,hu,z,hz⟩ := h
  obtain ⟨hc0,x,hx,y,hy,hxy,ht,hb,u,heq⟩ := he
  refine ⟨by rw [card_insert_of_notMem hc,ha],by simp [hc0.symm,hzero],
    x::y::l,by simp only [List.length_cons]; omega,?_,?_,v*u*z,?_⟩
  · intro a h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hx,Or.inr (ht ▸ mem_insert_self _ _)⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hy,hb.imp_right fun h => mem_insert.mpr (Or.inl h)⟩
    exact ⟨(hr a h).1,(hr a h).2.imp_right fun h => mem_insert_of_mem h⟩
  · intro b h
    rcases mem_insert.mp h with rfl | h
    · have hnx : x ∉ l := by
        intro h
        have h' := (hr x h).2
        rw [ht] at h'
        exact h'.elim hc0 hc
      exact ⟨x,ht,by rw [List.count_cons_self,List.count_cons_of_ne hxy.symm,
        List.count_eq_zero_of_not_mem hnx]⟩
    obtain ⟨a,hta,ha⟩ := hu b h
    have hxa : x ≠ a := by
      intro q
      rw [q,hta] at ht
      exact hc (ht ▸ h)
    have hya : y ≠ a := by
      intro q
      rw [q,hta] at hb
      exact hb.elim (fun q => hzero (q ▸ h)) (fun q => hc (q ▸ h))
    exact ⟨a,hta,by rw [List.count_cons_of_ne hxa,List.count_cons_of_ne hya,ha]⟩
  · rw [List.prod_cons,List.prod_cons,← mul_assoc,heq,mul_assoc _ l.prod,hz]
    ring

lemma square_cancel {X R Z : ℕ} (hR : 0 < R) (h : X*R^2 = Z^2) :
    ∃ z : ℕ, X = z^2 := by
  have hd : R ∣ Z := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (h ▸ dvd_mul_left _ _)
  obtain ⟨z,rfl⟩ := hd
  refine ⟨z,Nat.eq_of_mul_eq_mul_right (show 0 < R^2 by positivity) ?_⟩
  rw [h]; ring

/-- A second walk with the same length and endpoints must see every
color of the first walk. Otherwise their rows give a forbidden product. -/
lemma subset (hf : Free W (2*k)) (hr : 0 < root) (hj : j ≤ k)
    (h : Trace W tag root v j A) (h' : Trace W tag root v j B) : A ⊆ B := by
  obtain ⟨_,hz,l,hl,hs,hu,a,ha⟩ := h
  obtain ⟨_,_,r,hl',hs',_,b,hb⟩ := h'
  intro c hc
  by_contra hn
  obtain ⟨x,ht,hx⟩ := hu c hc
  have hnr : x ∉ r := by
    intro h
    have hh := (hs' x h).2
    rw [ht] at hh
    exact hh.elim (fun h => hz (h ▸ hc)) hn
  apply hf (l++r) (2*j) (by rw [List.length_append,hl,hl']; omega) (by omega)
  · intro x hx'
    exact (List.mem_append.mp hx').elim (fun h => (hs _ h).1) (fun h => (hs' _ h).1)
  · exact ⟨x,by rw [List.count_append,hx,List.count_eq_zero_of_not_mem hnr]⟩
  · apply square_cancel (Z := v*a*b) hr
    rw [List.prod_append]
    calc
      _ = (l.prod*root)*(r.prod*root) := by ring
      _ = _ := by rw [ha,hb]; ring

end Trace
end E137

namespace E137

open Finset

abbrev Arc (α : Type) := α × ℕ × α

namespace Arc

variable {α : Type} [DecidableEq α]

def rev (e : Arc α) : Arc α := (e.2.2,e.2.1,e.1)

def outgoing (E : Finset (Arc α)) (v : α) := E.filter (fun e => e.1 = v)

structure Graph (V : Finset α) (E : Finset (Arc α)) : Prop where
  inside : ∀ e ∈ E, e.1 ∈ V ∧ e.2.2 ∈ V
  reverse : ∀ e ∈ E, rev e ∈ E
  proper : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → e.2.1 = f.2.1 → e = f

variable {V : Finset α} {E : Finset (Arc α)}

omit [DecidableEq α] in
lemma Graph.incoming (h : Graph V E) {e f : Arc α} (he : e ∈ E) (hf : f ∈ E)
    (hw : e.2.2 = f.2.2) (hc : e.2.1 = f.2.1) : e = f :=
  congrArg rev (h.proper _ (h.reverse e he) _ (h.reverse f hf) hw hc)

/-- Discard low degree vertices until all remaining vertices have many
outgoing colors. The cardinality counts both edge orientations. -/
lemma prune {D : ℕ} (h : Graph V E) (he : 2*D*V.card < E.card) :
    ∃ U ⊆ V, ∃ F ⊆ E, Graph U F ∧ U.Nonempty ∧
      ∀ v ∈ U, D < (outgoing F v).card := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    by_cases hmin : ∀ v ∈ V, D < (outgoing E v).card
    · obtain ⟨e,he'⟩ := card_pos.mp (show 0 < E.card by omega)
      exact ⟨V,Subset.rfl,E,Subset.rfl,h,⟨_,(h.inside _ he').1⟩,hmin⟩
    push Not at hmin
    obtain ⟨v,hv,hd⟩ := hmin
    let A := outgoing E v
    let F := E.filter fun e => e.1 ≠ v ∧ e.2.2 ≠ v
    have hF : F ⊆ E := filter_subset _ _
    have hg : Graph (V.erase v) F := by
      constructor
      · intro e he
        obtain ⟨he,h1,h2⟩ := mem_filter.mp he
        obtain ⟨ha,hb⟩ := h.inside _ he
        exact ⟨mem_erase.mpr ⟨h1,ha⟩,mem_erase.mpr ⟨h2,hb⟩⟩
      · intro e he
        obtain ⟨he,h1,h2⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨h.reverse e he,h2,h1⟩
      · exact fun e he f hf => h.proper e (hF he) f (hF hf)
    have hsub : E ⊆ F ∪ A ∪ A.image rev := by
      intro e he
      by_cases h1 : e.1 = v
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,h1⟩))
      by_cases h2 : e.2.2 = v
      · exact mem_union_right _ (mem_image.mpr
          ⟨rev e,mem_filter.mpr ⟨h.reverse e he,h2⟩,rfl⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,h1,h2⟩))
    have hc : E.card ≤ F.card + D + D :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
          (card_image_le.trans hd)))
    have hh : 2*D*(V.erase v).card < F.card := by
      have hvv : V.card = (V.erase v).card+1 := (card_erase_add_one hv).symm
      rw [hvv,mul_add,mul_one] at he
      omega
    obtain ⟨U,hu,G,hG,hr⟩ := ih (V.erase v) (erase_ssubset hv) hg hh
    exact ⟨U,hu.trans (erase_subset _ _),G,hG.trans hF,hr⟩

end Arc
end E137

namespace E137.Arc

open Finset

/- The colored-walk idea is motivated by Lemma 2.5 in Hsieh, Kothari,
Mohanty, Munhá Correia and Sudakov, arXiv:2401.11590. We need fixed
length at polynomially growing degree, with each edge carrying two rows. -/

variable {α : Type} [DecidableEq α]
variable {W : Finset ℕ} {V : Finset α} {E : Finset (Arc α)}
variable {tag : ℕ → ℕ} {val : α → ℕ} {root j k D : ℕ}

open Classical in
noncomputable def reached (W : Finset ℕ) (tag : ℕ → ℕ) (V : Finset α)
    (val : α → ℕ) (root j : ℕ) :=
  V.filter fun v => ∃ C, Trace W tag root (val v) j C

/-- Count arcs with a new color by their starts, then by their ends. -/
lemma expand (hf : Free W (2*k)) (hr : 0 < root) (hj : j < k)
    (hg : Graph V E)
    (he : ∀ e ∈ E, Link W tag (val e.1) (val e.2.2) e.2.1)
    (hm : ∀ v ∈ V, (D+1)*k < (outgoing E v).card) :
    (reached W tag V val root j).card * D ≤ (reached W tag V val root (j+1)).card := by
  classical
  let S := reached W tag V val root j
  let T := reached W tag V val root (j+1)
  let F := E.filter (fun e => ∃ C, Trace W tag root (val e.1) j C ∧ e.2.1 ∉ C)
  have f1 : Set.MapsTo (fun e : Arc α => e.1) F S := by
    intro e h
    obtain ⟨he,C,hc,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(hg.inside _ he).1,C,hc⟩
  have f2 : Set.MapsTo (fun e : Arc α => e.2.2) F T := by
    intro e h
    obtain ⟨ha,C,hc,hne⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(hg.inside _ ha).2,_,hc.advance (he _ ha) hne⟩
  have hs : S.card*(D*(j+1)) ≤ F.card := by
    rw [card_eq_sum_card_fiberwise f1,← sum_const_nat
      (s := S) (f := fun _ => D*(j+1)) (fun _ _ => rfl)]
    apply sum_le_sum
    intro v h
    obtain ⟨hv,C,hc⟩ := mem_filter.mp h
    let B := (outgoing E v).filter fun e => e.2.1 ∈ C
    have hb : B.card ≤ C.card := by
      apply card_le_card_of_injOn (fun e : Arc α => e.2.1)
      · exact fun _ h => (mem_filter.mp h).2
      · intro e he f hf hcol
        obtain ⟨he,hs⟩ := mem_filter.mp (mem_filter.mp he).1
        obtain ⟨hf,ht⟩ := mem_filter.mp (mem_filter.mp hf).1
        exact hg.proper e he f hf (hs.trans ht.symm) hcol
    have hub : outgoing E v ⊆ outgoing F v ∪ B := by
      intro e hh
      obtain ⟨ha,hs⟩ := mem_filter.mp hh
      by_cases h : e.2.1 ∈ C
      · exact mem_union_right _ (mem_filter.mpr ⟨hh,h⟩)
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨ha,C,by rw [hs]; exact hc,h⟩,hs⟩)
    have hbound := (card_le_card hub).trans (card_union_le _ _)
    have hdeg := hm v hv
    have ht := Nat.mul_le_mul_left D (show j+1 ≤ k by omega)
    rw [add_mul,one_mul] at hdeg
    rw [hc.1] at hb
    change D*(j+1) ≤ (outgoing F v).card
    omega
  have ht : F.card ≤ T.card*(j+1) := by
    rw [card_eq_sum_card_fiberwise f2,← sum_const_nat
      (s := T) (f := fun _ => j+1) (fun _ _ => rfl)]
    apply sum_le_sum
    intro w h
    obtain ⟨_,C,hc⟩ := mem_filter.mp h
    rw [← hc.1]
    apply card_le_card_of_injOn (fun e : Arc α => e.2.1)
    · intro e hh
      obtain ⟨ha,hw⟩ := mem_filter.mp hh
      obtain ⟨he',A,ha,hne⟩ := mem_filter.mp ha
      have hnext := ha.advance (he _ he') hne
      change e.2.2 = w at hw
      rw [hw] at hnext
      exact hnext.subset hf hr hj hc (mem_insert_self _ _)
    · intro e he f hf hcol
      obtain ⟨he,hs⟩ := mem_filter.mp he
      obtain ⟨hf,ht⟩ := mem_filter.mp hf
      exact hg.incoming (mem_filter.mp he).1 (mem_filter.mp hf).1 (hs.trans ht.symm) hcol
  rw [← mul_assoc] at hs
  exact Nat.le_of_mul_le_mul_right (hs.trans ht) (by omega)

/-- A sparse graph bound obtained without an external graph theorem. -/
lemma arc_bound (hf : Free W (2*k)) (hV : V.card < D^k)
    (hg : Graph V E) (hv : ∀ v ∈ V, 0 < val v)
    (he : ∀ e ∈ E, Link W tag (val e.1) (val e.2.2) e.2.1) :
    E.card ≤ 2*((D+1)*k)*V.card := by
  classical
  by_contra hb
  obtain ⟨U,hu,F,hf',hg',⟨a,ha⟩,hm⟩ := prune hg (lt_of_not_ge hb)
  have hr := hv a (hu ha)
  have hreach (j : ℕ) (h : j ≤ k) : D^j ≤ (reached W tag U val (val a) j).card := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,∅,Trace.start _ _ _⟩⟩
    | succ j ih =>
      rw [pow_succ]
      exact (Nat.mul_le_mul_right D (ih (by omega))).trans
        (expand hf hr h hg' (fun e hh => he e (hf' hh)) hm)
  exact (not_le_of_gt hV) ((hreach k le_rfl).trans
    (card_le_card fun _ h => hu (mem_filter.mp h).1))

end E137.Arc

namespace E137

open Finset

/-- Select one representative from every fiber of a map on a finite set. -/
lemma pick_reps {α : Type} (S : Finset ℕ) (g : ℕ → α) :
    ∃ R ⊆ S, Set.InjOn g R ∧ ∃ f : ℕ → ℕ, ∀ x ∈ S, f x ∈ R ∧ g (f x) = g x := by
  classical
  have h : ∀ a ∈ S.image g, ∃ x ∈ S, g x = a := fun _ h => mem_image.mp h
  choose! r hr he using h
  let R := (S.image g).image r
  have hR : R ⊆ S := by
    intro x h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact hr a ha
  have hi : Set.InjOn g R := by
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [he a ha,he b hb] at hxy
    rw [hxy]
  exact ⟨R,hR,hi,fun x => r (g x),fun x hx =>
    ⟨mem_image_of_mem _ (mem_image_of_mem _ hx),he _ (mem_image_of_mem _ hx)⟩⟩

/-- At small cost, enforce uniqueness of one of the pairs of coordinates
of our triples. The extra rows are joined to their representatives. -/
lemma strip {W S V : Finset ℕ} {k D : ℕ} (hf : Free W (2*k)) (hS : S ⊆ W)
    (hV : V.card < D^k) (hv : ∀ z ∈ V, 0 < z)
    {α : Type} (g : ℕ → α) (w : ℕ → ℕ) (hw : ∀ x ∈ S, w x ∈ V)
    (he : ∀ x ∈ S, ∀ y ∈ S, g x = g y → ∃ z, x*y = w x*w y*z^2) :
    ∃ R ⊆ S, Set.InjOn g R ∧ S.card ≤ R.card + 2*((D+1)*k)*V.card := by
  classical
  obtain ⟨R,hR,hr,f,hf'⟩ := pick_reps S g
  let B := S \ R
  let e := fun x => (w x,x+1,w (f x))
  let E := B.image e ∪ B.image (fun x => Arc.rev (e x))
  let tag := fun x => if x ∈ B then x+1 else 0
  have casesE (a : Arc ℕ) (ha : a ∈ E) : ∃ x ∈ B, a = e x ∨ a = Arc.rev (e x) := by
    rcases mem_union.mp ha with h | h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨x,hx,Or.inl rfl⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨x,hx,Or.inr rfl⟩
  have hg : Arc.Graph V E := by
    constructor
    · intro a ha
      obtain ⟨x,hx,he⟩ := casesE a ha
      have hs := (mem_sdiff.mp hx).1
      have hfs := hR (hf' x hs).1
      rcases he with rfl | rfl
      · exact ⟨hw _ hs,hw _ hfs⟩
      · exact ⟨hw _ hfs,hw _ hs⟩
    · intro a ha
      obtain ⟨x,hx,rfl | rfl⟩ := casesE a ha
      · exact mem_union_right _ (mem_image_of_mem _ hx)
      · exact mem_union_left _ (mem_image_of_mem _ hx)
    · intro a ha b hb hsrc hcol
      obtain ⟨x,hx,ha⟩ := casesE a ha
      obtain ⟨y,hy,hb⟩ := casesE b hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [Arc.rev,e,Nat.add_right_cancel_iff] at hsrc hcol ⊢ <;>
        subst y <;> simp [hsrc]
  have hs : ∀ a ∈ E, Link W tag (id a.1) (id a.2.2) a.2.1 := by
    intro a ha
    obtain ⟨x,hx,he'⟩ := casesE a ha
    obtain ⟨hs,hb⟩ := mem_sdiff.mp hx
    obtain ⟨hfr,hfe⟩ := hf' x hs
    have hne : x ≠ f x := fun hh => hb (hh.symm ▸ hfr)
    have hnb : f x ∉ B := fun h => (mem_sdiff.mp h).2 hfr
    have hl : Link W tag (w x) (w (f x)) (x+1) :=
      ⟨by omega,x,hS hs,f x,hS (hR hfr),hne,if_pos hx,Or.inl (if_neg hnb),
        he x hs (f x) (hR hfr) hfe.symm⟩
    rcases he' with rfl | rfl
    · exact hl
    · exact hl.symm
  have hcount := Arc.arc_bound hf hV hg (val := id) hv hs
  have hu : B.card ≤ E.card := by
    apply card_le_card_of_injOn e
    · exact fun _ hx => mem_union_left _ (mem_image_of_mem _ hx)
    · intro x _ y _ hxy
      exact Nat.add_right_cancel (congrArg (fun z : Arc ℕ => z.2.1) hxy)
  refine ⟨R,hR,hr,?_⟩
  have hc : B.card + R.card = S.card := card_sdiff_add_card_eq_card hR
  omega

end E137

namespace E137

open Finset

def equalColors (S : Finset ℕ) (p : ℕ → ℕ) :=
  (S ×ˢ S).filter fun z => p z.1 = p z.2 ∧ z.1 ≠ z.2

lemma mem_equalColors {x y : ℕ} {S : Finset ℕ} {p : ℕ → ℕ} :
    (x,y) ∈ equalColors S p ↔ (x ∈ S ∧ y ∈ S) ∧ p x = p y ∧ x ≠ y := by
  simp only [equalColors,mem_filter,mem_product]

lemma color_pairs {S P : Finset ℕ} (p : ℕ → ℕ) (hp : ∀ x ∈ S, p x ∈ P) :
    S.card^2 ≤ P.card * (S.card + (equalColors S p).card) := by
  let L := fun c => S.filter fun x => p x = c
  have he : S.card = ∑ c ∈ P, (L c).card := card_eq_sum_card_fiberwise
    (f := p) (fun _ hx => hp _ hx)
  have hc := sum_mul_sq_le_sq_mul_sq P (fun _ => 1) (fun c => (L c).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,← he] at hc
  apply hc.trans
  apply Nat.mul_le_mul_left
  let T := fun c => L c ×ˢ L c
  have hd : (↑P : Set ℕ).PairwiseDisjoint T := by
    intro c _ d _ hcd
    apply disjoint_left.mpr
    intro z h1 h2
    exact hcd (((mem_filter.mp (mem_product.mp h1).1).2).symm.trans
      (mem_filter.mp (mem_product.mp h2).1).2)
  have hs : P.biUnion T ⊆ S.image (fun x => (x,x)) ∪ equalColors S p := by
    rintro ⟨x,y⟩ h
    obtain ⟨c,_,hx⟩ := mem_biUnion.mp h
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    obtain ⟨hx,hp⟩ := mem_filter.mp h1
    obtain ⟨hy,hq⟩ := mem_filter.mp h2
    by_cases h : x = y
    · subst y
      exact mem_union_left _ (mem_image_of_mem _ hx)
    · exact mem_union_right _ (mem_equalColors.mpr ⟨⟨hx,hy⟩,hp.trans hq.symm,h⟩)
  have hcnt := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  rw [card_biUnion hd] at hcnt
  simpa only [T,card_product,sq] using hcnt

/-- Cross the two remaining coordinates for each pair sharing p.
The two projection hypotheses make each color a matching. -/
lemma cross_bound {W S U V : Finset ℕ} {k D : ℕ}
    (hf : Free W (2*k)) (hs : S ⊆ W)
    (hu : ∀ x ∈ U, 0 < x) (hv : ∀ y ∈ V, 0 < y)
    (hsize : U.card*V.card < D^k)
    (a p b : ℕ → ℕ) (ha : ∀ x ∈ S, a x ∈ U) (hb : ∀ x ∈ S, b x ∈ V)
    (hp : ∀ x ∈ S, 0 < p x)
    (h1 : Set.InjOn (fun x => (p x,a x)) S)
    (h2 : Set.InjOn (fun x => (p x,b x)) S)
    (he : ∀ x ∈ S, ∃ z, x = a x*p x*b x*z^2) :
    (equalColors S p).card ≤ 2*((D+1)*k)*(U.card*V.card) := by
  let T := U ×ˢ V
  let v : ℕ × ℕ → ℕ := fun w => w.1*w.2
  let f : ℕ × ℕ → Arc (ℕ × ℕ) :=
    fun z => ((a z.1,b z.2),p z.1,(a z.2,b z.1))
  let E := (equalColors S p).image f
  have uniq {z w : ℕ × ℕ} (hz : z ∈ equalColors S p) (hw : w ∈ equalColors S p)
      (hs : (f z).1 = (f w).1) (hc : (f z).2.1 = (f w).2.1) : z = w := by
    obtain ⟨x,y⟩ := z
    obtain ⟨t,u⟩ := w
    obtain ⟨⟨hx,hy⟩,hxy,_⟩ := mem_equalColors.mp hz
    obtain ⟨⟨ht,hu⟩,htu,_⟩ := mem_equalColors.mp hw
    change p x = p t at hc
    change (a x,b y) = (a t,b u) at hs
    have hpt := hxy.symm.trans (hc.trans htu)
    exact Prod.ext (h1 hx ht (Prod.ext hc (Prod.mk.inj hs).1))
      (h2 hy hu (Prod.ext hpt (Prod.mk.inj hs).2))
  have hg : Arc.Graph T E := by
    constructor
    · intro e h
      obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp h
      obtain ⟨⟨hx,hy⟩,_,_⟩ := mem_equalColors.mp hh
      exact ⟨mem_product.mpr ⟨ha _ hx,hb _ hy⟩,mem_product.mpr ⟨ha _ hy,hb _ hx⟩⟩
    · intro e h
      obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp h
      obtain ⟨⟨hx,hy⟩,hxy,hne⟩ := mem_equalColors.mp hh
      exact mem_image.mpr ⟨(y,x),mem_equalColors.mpr ⟨⟨hy,hx⟩,hxy.symm,hne.symm⟩,
        by simp [Arc.rev,f,hxy]⟩
    · intro e h g h' hsrc hcol
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h'
      exact congrArg f (uniq hz hw hsrc hcol)
  have hL : ∀ e ∈ E, Link W p (v e.1) (v e.2.2) e.2.1 := by
    intro e h
    obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp h
    obtain ⟨⟨hx,hy⟩,hxy,hne⟩ := mem_equalColors.mp hh
    obtain ⟨r,hr⟩ := he x hx
    obtain ⟨s,hs'⟩ := he y hy
    refine ⟨(hp x hx).ne',x,hs hx,y,hs hy,hne,rfl,Or.inr hxy.symm,p x*r*s,?_⟩
    change x*y = a x*b y*(a y*b x)*(p x*r*s)^2
    calc
      _ = (a x*p x*b x*r^2)*(a y*p y*b y*s^2) := congrArg₂ (· * ·) hr hs'
      _ = _ := by rw [hxy]; ring
  have hpos : ∀ z ∈ T, 0 < v z := fun z h =>
    Nat.mul_pos (hu _ (mem_product.mp h).1) (hv _ (mem_product.mp h).2)
  have hct : T.card = U.card*V.card := card_product _ _
  have hce : E.card = (equalColors S p).card := card_image_of_injOn
    (fun z hz w hw h => uniq hz hw (congrArg Prod.fst h) (congrArg (fun e => e.2.1) h))
  rw [← hce,← hct]
  exact Arc.arc_bound hf (hct.trans_lt hsize) hg hpos hL

end E137

namespace E137

open Finset

def graphCost (k D : ℕ) := 2*((D+1)*k)

lemma triple_count {W S U P V : Finset ℕ} {k D : ℕ}
    (hf : Free W (2*k)) (hs : S ⊆ W)
    (hu : ∀ x ∈ U, 0 < x) (hv : ∀ y ∈ V, 0 < y)
    (hU : U.card < D^k) (hV : V.card < D^k) (hsize : U.card*V.card < D^k)
    (a p b : ℕ → ℕ) (ha : ∀ x ∈ S, a x ∈ U) (hb : ∀ x ∈ S, b x ∈ V)
    (hp : ∀ x ∈ S, p x ∈ P) (hpos : ∀ x ∈ S, 0 < p x)
    (he : ∀ x ∈ S, ∃ z, x = a x*p x*b x*z^2) :
    ∃ r : ℕ, S.card ≤ r + graphCost k D * (U.card + V.card) ∧
      r^2 ≤ P.card * (r + graphCost k D * (U.card*V.card)) := by
  have he1 : ∀ x ∈ S, ∀ y ∈ S, (p x,a x) = (p y,a y) →
      ∃ z, x*y = b x*b y*z^2 := by
    intro x hx y hy h
    obtain ⟨r,hr⟩ := he x hx
    obtain ⟨s,hs⟩ := he y hy
    refine ⟨a x*p x*r*s,?_⟩
    calc
      _ = (a x*p x*b x*r^2)*(a y*p y*b y*s^2) := congrArg₂ (· * ·) hr hs
      _ = _ := by rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]; ring
  have he2 : ∀ x ∈ S, ∀ y ∈ S, (p x,b x) = (p y,b y) →
      ∃ z, x*y = a x*a y*z^2 := by
    intro x hx y hy h
    obtain ⟨r,hr⟩ := he x hx
    obtain ⟨s,hs⟩ := he y hy
    refine ⟨b x*p x*r*s,?_⟩
    calc
      _ = (a x*p x*b x*r^2)*(a y*p y*b y*s^2) := congrArg₂ (· * ·) hr hs
      _ = _ := by rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]; ring
  obtain ⟨R,hR,hi,h1⟩ := strip hf hs hV hv (fun x => (p x,a x)) b hb he1
  obtain ⟨Q,hQ,hj,h2⟩ := strip hf (hR.trans hs) hU hu (fun x => (p x,b x)) a
    (fun x hx => ha x (hR hx)) (fun x hx y hy => he2 x (hR hx) y (hR hy))
  have hqs := hQ.trans hR
  have hc := cross_bound hf (hqs.trans hs) hu hv hsize a p b
    (fun x hx => ha x (hqs hx)) (fun x hx => hb x (hqs hx)) (fun x hx => hpos x (hqs hx))
    (hi.mono (show (↑Q : Set ℕ) ⊆ R from hQ)) hj (fun x hx => he x (hqs hx))
  refine ⟨Q.card,?_,?_⟩
  · unfold graphCost
    rw [mul_add]
    omega
  · exact (color_pairs p (P := P) (S := Q) (fun x hx => hp x (hqs hx))).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _))

def walkLength (A : ℕ) := 2*A+1

lemma count_arithmetic {A T r s u v p N : ℕ} (ht : 2 ≤ T)
    (hu : u ≤ T^A) (hv : v ≤ T^A) (hp : p ≤ N) (hm : p*(u*v) ≤ T^(2*A+3))
    (h1 : s ≤ r + graphCost (walkLength A) T * (u+v))
    (h2 : r^2 ≤ p * (r + graphCost (walkLength A) T * (u*v))) :
    s ≤ 2*N + 16*(walkLength A)*T^(A+2) := by
  let k := walkLength A
  have hk : 1 ≤ k := Nat.succ_pos _
  have ht' : 0 < T := by omega
  have hc : graphCost k T ≤ 4*k*T := calc
    _ ≤ 2*((2*T)*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring
  have hstrip : graphCost k T * (u+v) ≤ 8*k*T^(A+2) := calc
    _ ≤ 4*k*T*(T^A+T^A) := Nat.mul_le_mul hc (Nat.add_le_add hu hv)
    _ = 8*k*T^(A+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht' (by omega))
  have hr : r ≤ 2*N + 8*k*T^(A+2) := by
    by_cases h : r ≤ 2*p
    · omega
    have hc' : r^2 ≤ 2*graphCost k T*(p*(u*v)) := by
      have hh := Nat.mul_le_mul_right r (le_of_not_ge h)
      rw [mul_add] at h2
      unfold k
      nlinarith only [h2,hh]
    have hsq : r^2 ≤ (8*k*T^(A+2))^2 := calc
      _ ≤ 2*(4*k*T)*T^(2*A+3) :=
        hc'.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) hm)
      _ = 8*k*(T^(A+2))^2 := by
        rw [← pow_mul,show (A+2)*2 = 2*A+3+1 by omega,pow_succ T (2*A+3)]
        ring
      _ ≤ _ := by
        rw [mul_pow (8*k)]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    exact ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq).trans (Nat.le_add_left _ _)
  change s ≤ 2*N + 16*k*T^(A+2)
  change s ≤ r + graphCost k T * (u+v) at h1
  have hh : 16*k*T^(A+2) = 2*(8*k*T^(A+2)) := by ring
  omega

end E137

namespace E137

open Finset

/-- Split any sufficiently small coefficient into a middle prime
(or 1) and two factors bounded by the same cutoff. -/
lemma split_at {c n H : ℕ} (hc : 0 < c) (hH : 0 < H) (h : c ≤ H^2)
    (hs : ∀ p ∈ c.primeFactors, p ≤ n) :
    ∃ a p b : ℕ, 0 < a ∧ a ≤ H ∧ p ∈ insert 1 n.primesLE ∧
      0 < b ∧ b ≤ H ∧ c = a*p*b := by
  by_cases hh : c ≤ H
  · exact ⟨c,1,1,hc,hh,mem_insert_self _ _,by decide,hH,by simp⟩
  have hex : ∃ d : ℕ, H < d ∧ d ∣ c := ⟨c,by omega,dvd_refl _⟩
  let d := Nat.find hex
  obtain ⟨hd,hdiv⟩ : H < d ∧ d ∣ c := Nat.find_spec hex
  have hd0 : 0 < d := by omega
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hpn := hs p (Nat.mem_primeFactors.mpr ⟨hp,hpd.trans hdiv,hc.ne'⟩)
  have hb : d/p ≤ H := by
    by_contra hb
    exact Nat.find_min hex (m := d/p) (Nat.div_lt_self hd0 hp.one_lt)
      ⟨by omega,(Nat.div_dvd_of_dvd hpd).trans hdiv⟩
  have ha : c/d ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ hd0
    rw [Nat.div_mul_cancel hdiv]
    exact h.trans (by rw [sq]; exact Nat.mul_le_mul_left _ hd.le)
  exact ⟨c/d,p,d/p,Nat.div_pos (Nat.le_of_dvd hc hdiv) hd0,ha,
    mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨hpn,hp⟩),
    Nat.div_pos (Nat.le_of_dvd hd0 hpd) hp.pos,hb,
    by rw [mul_assoc,Nat.mul_div_cancel' hpd,Nat.div_mul_cancel hdiv]⟩

lemma discretize {x A T : ℕ} (ht : 2 ≤ T) (hx : 0 < x) (h : x ≤ T^A) :
    ∃ i ≤ A, x ≤ T^i ∧ T^i ≤ x*T := by
  have he : ∃ i : ℕ, x ≤ T^i := ⟨A,h⟩
  refine ⟨Nat.find he,Nat.find_min' he h,Nat.find_spec he,?_⟩
  cases h0 : Nat.find he with
  | zero => rw [pow_zero]; exact Nat.mul_pos hx (by omega)
  | succ i =>
    have hh := Nat.find_min he (m := i) (by omega)
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (le_of_not_ge hh)

/-- The set in one box need not come with a unique factorization. -/
def InBox (n T A i j x : ℕ) : Prop :=
  ∃ a p b z : ℕ, 0 < a ∧ a ≤ T^i ∧ p ∈ insert 1 n.primesLE ∧
    0 < b ∧ b ≤ T^j ∧ p*(T^i*T^j) ≤ T^(2*A+3) ∧ x = a*p*b*z^2

lemma box_count {n T A i j : ℕ} {S W : Finset ℕ}
    (ht : 2 ≤ T) (hi : i ≤ A) (hj : j ≤ A)
    (hf : Free W (2*walkLength A)) (hs : S ⊆ W)
    (hb : ∀ x ∈ S, InBox n T A i j x) :
    S.card ≤ 2*(n.primesLE.card+1) + 16*(walkLength A)*T^(A+2) := by
  classical
  unfold InBox at hb
  choose! a p b z ha0 ha hp hb0 hb hu he using hb
  let P := (insert 1 n.primesLE).filter (fun q => q*(T^i*T^j) ≤ T^(2*A+3))
  let U := Icc 1 (T^i)
  let V := Icc 1 (T^j)
  have hU : U.card = T^i := by simp [U]
  have hV : V.card = T^j := by simp [V]
  have ht0 : 0 < T := by omega
  have hp0 (q) (hq : q ∈ insert 1 n.primesLE) : 0 < q := by
    rcases mem_insert.mp hq with rfl | h
    · decide
    · exact (Nat.prime_of_mem_primesLE h).pos
  have hP : P.card ≤ n.primesLE.card+1 :=
    (card_le_card (filter_subset _ _)).trans (card_insert_le _ _)
  have hmul : P.card * (U.card*V.card) ≤ T^(2*A+3) := by
    rw [hU,hV]
    let B := T^(2*A+3) / (T^i*T^j)
    have hprod : 0 < T^i*T^j := by positivity
    apply (Nat.le_div_iff_mul_le hprod).mp
    have hc : P.card ≤ (Icc 1 B).card := by
      apply card_le_card
      intro q hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_Icc.mpr ⟨hp0 q h1,(Nat.le_div_iff_mul_le hprod).mpr h2⟩
    simpa [B] using hc
  have hua : U.card ≤ T^A := hU.trans_le (Nat.pow_le_pow_right ht0 hi)
  have hva : V.card ≤ T^A := hV.trans_le (Nat.pow_le_pow_right ht0 hj)
  have hlim : T^A < T^(walkLength A) :=
    Nat.pow_lt_pow_right ht (by unfold walkLength; omega)
  have huv : U.card*V.card < T^(walkLength A) := by
    rw [hU,hV,← pow_add]
    exact Nat.pow_lt_pow_right ht (by unfold walkLength; omega)
  obtain ⟨r,h1,h2⟩ := triple_count hf hs (U := U) (V := V) (P := P)
    (fun _ h => (mem_Icc.mp h).1) (fun _ h => (mem_Icc.mp h).1)
    (hua.trans_lt hlim) (hva.trans_lt hlim) huv a p b
    (fun x h => mem_Icc.mpr ⟨ha0 x h,ha x h⟩)
    (fun x h => mem_Icc.mpr ⟨hb0 x h,hb x h⟩)
    (fun x h => mem_filter.mpr ⟨hp x h,hu x h⟩)
    (fun x h => hp0 _ (hp x h)) (fun x h => ⟨_,he x h⟩)
  exact count_arithmetic ht hua hva hP hmul h1 h2

def SmallKernel (n H x : ℕ) : Prop :=
  ∃ c a : ℕ, 0 < c ∧ c ≤ H^2 ∧ (∀ p ∈ c.primeFactors, p ≤ n) ∧ x = c*a^2

theorem smooth_count {n T A : ℕ} {W : Finset ℕ}
    (ht : 2 ≤ T) (hf : Free W (2*walkLength A)) (S : Finset ℕ) (hs : S ⊆ W)
    (hb : ∀ x ∈ S, SmallKernel n (T^A) x) :
    S.card ≤ (A+1)^2 * (2*(n.primesLE.card+1)+16*walkLength A*T^(A+2)) := by
  classical
  let L := range (A+1) ×ˢ range (A+1)
  let F := fun v : ℕ × ℕ => S.filter (InBox n T A v.1 v.2)
  have ht0 : 0 < T := by omega
  have hc : S ⊆ L.biUnion F := by
    intro x hx
    obtain ⟨c,z,hc,hhi,hp,he⟩ := hb x hx
    obtain ⟨a,p,b,ha,ha',hp,hb,hb',he'⟩ := split_at hc (by positivity) hhi hp
    obtain ⟨i,hi,h1,h2⟩ := discretize ht ha ha'
    obtain ⟨j,hj,h3,h4⟩ := discretize ht hb hb'
    have hbox : p*(T^i*T^j) ≤ T^(2*A+3) := calc
      _ ≤ p*(a*T*(b*T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h4)
      _ = c*T^2 := by rw [he']; ring
      _ ≤ (T^A)^2*T^2 := Nat.mul_le_mul_right _ hhi
      _ = T^(A*2+2) := by rw [pow_add,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right ht0 (by omega)
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr (by omega : i < A+1),
      mem_range.mpr (by omega : j < A+1)⟩,mem_filter.mpr
      ⟨hx,a,p,b,z,ha,h1,hp,hb,h3,hbox,by rw [he,he']⟩⟩
  have he : L.card = (A+1)^2 := by simp [L,sq]
  rw [← he]
  apply (card_le_card hc).trans
  apply card_biUnion_le_card_mul
  intro v hv
  obtain ⟨h1,h2⟩ := mem_product.mp hv
  exact box_count (n := n) (i := v.1) (j := v.2) ht
    (Nat.le_of_lt_succ (mem_range.mp h1)) (Nat.le_of_lt_succ (mem_range.mp h2)) hf
    ((filter_subset _ _).trans hs) (fun _ h => (mem_filter.mp h).2)

end E137

namespace E137

open Real Finset

lemma split_medium {t u v : ℕ} (ht : t ≤ u) (hu : u ≤ v) :
    medium t v = medium t u ∪ medium u v ∧ Disjoint (medium t u) (medium u v) := by
  constructor
  · ext p
    simp only [mem_union,mem_medium]
    constructor
    · rintro ⟨hl,hp,hg⟩
      rcases le_or_gt p u with h | h
      · exact Or.inl ⟨h,hp,hg⟩
      · exact Or.inr ⟨hl,hp,h⟩
    · rintro (⟨h,hp,hg⟩ | ⟨hl,hp,h⟩)
      · exact ⟨h.trans hu,hp,hg⟩
      · exact ⟨hl,hp,ht.trans_lt h⟩
  · exact disjoint_left.mpr fun p hp hq =>
      (not_lt.mpr (mem_medium.mp hp).1) (mem_medium.mp hq).2.2

noncomputable def mass (P : Finset ℕ) := ∑ p ∈ P, (p:ℝ)⁻¹

/-- Each band (t,t^4] contributes at least 1/8 to the reciprocal sum. -/
lemma one_band {t : ℕ} (ht : 64 ≤ t) : 1 ≤ 8*mass (medium t (t^4)) := by
  have ht0 : 0 < t := by omega
  have hlt : 0 < log t := log_pos (by exact_mod_cast (show 1 < t by omega))
  have hl := log_large ht
  have htn := Nat.le_self_pow (by decide : 4 ≠ 0) t
  have hu : t.primesLE ∪ medium t (t^4) = (t^4).primesLE := by
    ext p
    simp only [mem_union,mem_medium,Nat.mem_primesLE]
    constructor
    · rintro (⟨hp,hq⟩ | ⟨hp,hq,_⟩)
      · exact ⟨hp.trans htn,hq⟩
      · exact ⟨hp,hq⟩
    · rintro ⟨hp,hq⟩
      rcases le_or_gt p t with h | h
      · exact Or.inl ⟨h,hq⟩
      · exact Or.inr ⟨hp,hq,h⟩
  have hd : Disjoint t.primesLE (medium t (t^4)) :=
    disjoint_left.mpr fun p hp hq =>
      (not_lt.mpr (Nat.mem_primesLE.mp hp).1) (mem_medium.mp hq).2.2
  have hb := sum_log_div_lower (by positivity : 0 < t^4)
  have he : log ((t^4:ℕ):ℝ) = 4*log t := by rw [Nat.cast_pow,log_pow]; norm_num
  rw [← hu,sum_union hd,he] at hb
  have hc : (∑ p ∈ medium t (t^4), log p / (p:ℝ)) ≤
      4*log t*mass (medium t (t^4)) := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,hq,_⟩ := mem_medium.mp hp
    have hh := log_le_log (by exact_mod_cast hq.pos : (0:ℝ) < p) (Nat.cast_le.mpr hp)
    rw [he] at hh
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  apply le_of_mul_le_mul_left _ hlt
  linarith only [hl,hb,hc,sum_log_div_le_nat t]

lemma many_bands {t : ℕ} (ht : 64 ≤ t) (j : ℕ) :
    (j:ℝ) ≤ 8*mass (medium t (t^(4^j))) := by
  induction j with
  | zero =>
    unfold mass
    rw [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)
  | succ j ih =>
    let u := t^(4^j)
    have htu : t ≤ u := Nat.le_self_pow (by positivity : (4:ℕ)^j ≠ 0) t
    obtain ⟨he,hd⟩ := split_medium htu (Nat.le_self_pow (by decide : 4 ≠ 0) u)
    have hb := one_band (ht.trans htu)
    have heq : t^(4^(j+1)) = u^4 := by rw [pow_succ 4 j,pow_mul]
    rw [heq,he]
    unfold mass at *
    rw [sum_union hd,Nat.cast_succ,mul_add]
    exact add_le_add ih hb

lemma band_size {t u : ℕ} : (medium t u).card ≤ u := by
  have hh : medium t u ⊆ Icc 1 u := by
    intro p hp
    obtain ⟨hl,hp,_⟩ := mem_medium.mp hp
    exact mem_Icc.mpr ⟨hp.pos,hl⟩
  simpa using card_le_card hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.lean#L41-L55 (via LTS Wiki)
lemma multiples_lower (m n d : ℕ) (hd : 0 < d) :
    n * (d:ℝ)⁻¹ - 1 ≤ (((Ioc m (m+n)).filter (fun x => d ∣ x)).card : ℝ) := by
  have hsub : ((Ioc 0 m).filter (fun x => d ∣ x)) ⊆
      ((Ioc 0 (m+n)).filter (fun x => d ∣ x)) := by
    intro x h
    simp only [mem_filter,mem_Ioc] at h ⊢
    omega
  have hdiff : ((Ioc m (m+n)).filter (fun x => d ∣ x)) =
      ((Ioc 0 (m+n)).filter (fun x => d ∣ x)) \
        ((Ioc 0 m).filter (fun x => d ∣ x)) := by
    ext x
    simp only [mem_filter,mem_Ioc,mem_sdiff]
    omega
  rw [hdiff,card_sdiff_of_subset hsub]
  simp only [Nat.Ioc_filter_dvd_card_eq_div]
  rw [← div_eq_mul_inv]
  apply (real_div_sub_one_le_nat_div n d hd).trans
  exact Nat.cast_le.mpr (width_lower m n d)

end E137

namespace E137

open Real Finset

noncomputable def flag (p x : ℕ) : ℝ := if p ∣ x then 1 else 0
noncomputable def visits (P : Finset ℕ) (x : ℕ) : ℝ := ∑ p ∈ P, flag p x

lemma visits_first (m n : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    n * mass P - (P.card : ℝ) ≤ ∑ x ∈ Ioc m (m+n), visits P x := by
  unfold mass visits flag
  rw [sum_comm,mul_sum]
  have h : (P.card : ℝ) = ∑ _p ∈ P, (1:ℝ) := by simp
  rw [h,← sum_sub_distrib]
  apply sum_le_sum
  intro p h
  rw [sum_cond,mul_one]
  exact multiples_lower m n p (hp p h).pos

lemma flags_pair (m n : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (∑ x ∈ Ioc m (m+n), flag p x * flag q x) ≤
      (n:ℝ) * ((p:ℝ)⁻¹ * (q:ℝ)⁻¹ +
        if p = q then (p:ℝ)⁻¹ else 0) + 1 := by
  by_cases h : p = q
  · subst q
    have e : ∀ x, flag p x * flag p x = if p ∣ x then (1:ℝ) else 0 := by
      intro x
      by_cases h : p ∣ x <;> simp [flag,h]
    simp_rw [e]
    rw [sum_cond,mul_one,if_pos trivial]
    apply (multiples_real hp.pos).trans
    rw [div_eq_mul_inv]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity)) _
  · have hc := (Nat.coprime_primes hp hq).mpr h
    have e : ∀ x, flag p x * flag q x = if p*q ∣ x then (1:ℝ) else 0 := by
      intro x
      have hh : p*q ∣ x ↔ p ∣ x ∧ q ∣ x :=
        ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases a : p ∣ x <;> by_cases b : q ∣ x <;> simp [flag,hh,a,b]
    simp_rw [e]
    rw [sum_cond,mul_one,if_neg h,add_zero]
    apply (multiples_real (Nat.mul_pos hp.pos hq.pos)).trans
    rw [Nat.cast_mul,div_eq_mul_inv,mul_inv]

lemma visits_second (m n : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    (∑ x ∈ Ioc m (m+n), visits P x ^ 2) ≤
      (n:ℝ) * (mass P ^ 2 + mass P) + (P.card:ℝ)^2 := by
  unfold visits mass
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm,← sum_add_distrib,mul_sum]
  have he : (P.card:ℝ) * P.card = ∑ _p ∈ P, (P.card : ℝ) := by simp
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro p h
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ P, ((n:ℝ) * ((p:ℝ)⁻¹ * (q:ℝ)⁻¹ +
        if p = q then (p:ℝ)⁻¹ else 0) + 1) := by
      apply sum_le_sum
      intro q hh
      exact flags_pair m n (hp p h) (hp q hh)
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_ite_eq, if_pos h]
      simp

lemma visits_algebra {n e y s q c : ℝ} (hn : 0 ≤ n) (_hy : 0 ≤ y)
    (hy1 : 64*y ≤ n) (hy2 : 64*y^2 ≤ n) (he : 2 ≤ e)
    (h1 : n*e-y ≤ s) (h2 : q ≤ n*(e^2+e)+y^2)
    (h3 : 2*(e+1)*s - q ≤ c*(e+1)^2) : 3*n ≤ 5*c := by
  have he' : 0 < e+1 := by linarith
  have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(e+1) by positivity)
  have hy3 := mul_le_mul_of_nonneg_left hy1 he'.le
  have hg := mul_nonneg hn (mul_nonneg (sub_nonneg.mpr he) he'.le)
  have hn' := mul_le_mul_of_nonneg_left he hn
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos he')
  linarith only [hn,hn',hg,hy2,hy3,hm,h2,h3]

def occupied (m n t : ℕ) := (Ioc m (m+n)).filter (fun x => t ≤ part n.primesLE x)

lemma visits_weight {m n t u : ℕ} (hu : u ≤ n) :
    2*(mass (medium t u)+1)*(∑ x ∈ Ioc m (m+n), visits (medium t u) x) -
      (∑ x ∈ Ioc m (m+n), visits (medium t u) x ^ 2) ≤
        ((occupied m n t).card:ℝ)*(mass (medium t u)+1)^2 := by
  unfold occupied
  rw [mul_sum,← sum_sub_distrib,← sum_cond]
  apply sum_le_sum
  intro x hx
  split_ifs with h
  · linarith only [sq_nonneg (visits (medium t u) x - (mass (medium t u)+1))]
  · have hv : visits (medium t u) x = 0 := by
      apply sum_eq_zero
      intro p hp
      obtain ⟨hp,hq,ht⟩ := mem_medium.mp hp
      have hnd : ¬ p ∣ x := by
        intro hd
        have hmem : p ∈ n.primesLE.filter (fun q => q ∣ x) :=
          mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp.trans hu,hq⟩,hd⟩
        have hpos := part_pos (P := n.primesLE) (fun _ h => Nat.prime_of_mem_primesLE h) x
        exact h (ht.le.trans (Nat.le_of_dvd hpos (dvd_prod_of_mem (fun z => z) hmem)))
      exact if_neg hnd
    simp [hv]

lemma occupied_lower {n t u : ℕ} (m : ℕ) (hu : 1 ≤ u) (hn : 64*u^2 ≤ n)
    (he : 2 ≤ mass (medium t u)) : 3*n ≤ 5*(occupied m n t).card := by
  have hu' := Nat.le_self_pow (by decide : 2 ≠ 0) u
  have hb : (medium t u).card ≤ u := band_size
  have h1 : 64*(medium t u).card ≤ n := by omega
  have h2 := (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hb 2)).trans hn
  have hp : ∀ p ∈ medium t u, p.Prime := fun p h => (mem_medium.mp h).2.1
  have h := visits_algebra (Nat.cast_nonneg n) (Nat.cast_nonneg (medium t u).card)
    (by exact_mod_cast h1) (by exact_mod_cast h2) he
    (visits_first m n hp) (visits_second m n hp)
    (visits_weight (by omega : u ≤ n))
  exact_mod_cast h

end E137

namespace E137

open Real Finset

lemma occupy_many {n T A : ℕ} (m : ℕ) (hT : 64 ≤ T)
    (hA : 128*(4^16)*2 ≤ A) (hn : T^(A+4) ≤ n) :
    3*n ≤ 5*(occupied m n (T^128)).card := by
  let t := T^128
  let u := t^(4^16)
  have ht0 : 0 < T := by omega
  have ht : 64 ≤ t := hT.trans (Nat.le_self_pow (by decide : 128 ≠ 0) _)
  have hu : t ≤ u := Nat.le_self_pow (by positivity : (4:ℕ)^16 ≠ 0) _
  have hl : 64*u^2 ≤ n := calc
    _ ≤ T*u^2 := Nat.mul_le_mul_right _ hT
    _ = T^(128*(4^16)*2+1) := by
      unfold u t
      rw [mul_comm T,← pow_mul,← pow_mul,← pow_succ,← mul_assoc 128]
    _ ≤ T^(A+4) := Nat.pow_le_pow_right ht0 (by omega)
    _ ≤ _ := hn
  apply occupied_lower m (show 1 ≤ u by omega) hl
  have hh := many_bands ht 16
  rw [show ((16:ℕ):ℝ) = 16 by norm_num] at hh
  change 2 ≤ mass (medium t (t^(4^16)))
  linarith

def costly (m n H : ℕ) :=
  (Ioc m (m+n)).filter (fun x => H^2 < part n.primesLE x)

lemma small_parts_upper {T A n : ℕ} (m : ℕ) (hn : 0 < n) (ht : 64 ≤ T)
    (hu : n ≤ T^(A+5)) :
    (∑ x ∈ Ioc m (m+n), log (part n.primesLE x)) ≤ (n:ℝ) * (A+6:ℝ)*log T := by
  have he : medium 1 n = n.primesLE := by
    ext p
    rw [mem_medium,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,h.2.one_lt⟩⟩
  have hlim := log_part_avg m n 1 (by decide) (by omega)
  rw [he,Nat.cast_one,log_one] at hlim
  have hl := log_le_log (by exact_mod_cast hn : (0:ℝ) < n) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_ofNat] at hl
  apply hlim.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [log_large ht]

lemma small_parts_lower {T A : ℕ} (m n : ℕ) (hT : 64 ≤ T) (hA : 128 ≤ 2*A) :
    (((2*A-128:ℕ):ℝ)*(costly m n (T^A)).card +
      128*((occupied m n (T^128)).card:ℝ)) * log T ≤
    ∑ x ∈ Ioc m (m+n), log (part n.primesLE x) := by
  have ht : 0 < T := by omega
  have hlo : (0:ℝ) < log T := log_pos (by exact_mod_cast (show 1 < T by omega))
  have hl : ((2*A-128:ℕ):ℝ) + 128 = 2*(A:ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hA
  unfold costly occupied
  rw [add_mul,mul_comm _ (Nat.cast (Finset.card _)),mul_assoc,
    mul_comm (128:ℝ),mul_assoc,← sum_cond,← sum_cond,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  split_ifs with h h' h'
  · rw [← add_mul,hl,mul_comm (2:ℝ),mul_assoc,← mul_assoc]
    have hh := log_le_log (by positivity : (0:ℝ) < ((T^A)^2:ℕ))
      (Nat.cast_le.mpr h.le)
    rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_ofNat] at hh
    linarith
  · have hh : T^128 ≤ (T^A)^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right ht (by omega)
    exact (h' (hh.trans h.le)).elim
  · have hh := log_le_log (by positivity : (0:ℝ) < (T^128:ℕ)) (Nat.cast_le.mpr h')
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hh
    rwa [zero_add]
  · rw [zero_add]
    exact log_natCast_nonneg _

lemma costly_arithmetic {A n C O : ℕ} (hA : 65 ≤ A) (ho : 3*n ≤ 5*O)
    (hb : (2*A-128)*C + 128*O ≤ n*(A+6)) : 2*A*C + 6*n ≤ A*n := by
  have he (x : ℕ) : 2*A*x = (2*A-128)*x+128*x := by
    rw [← add_mul,Nat.sub_add_cancel (by omega)]
  have he' := he n
  rw [mul_assoc] at he'
  rw [mul_add,mul_comm n A,mul_comm n 6] at hb
  have hc : 2*C ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*A-128 by omega)
    rw [mul_left_comm]
    omega
  rw [he C]
  omega

lemma costly_bound {T A n : ℕ} (m : ℕ) (hT : 64 ≤ T) (hA : 128*(4^16)*2 ≤ A)
    (hn : T^(A+4) ≤ n) (hu : n ≤ T^(A+5)) :
    2*A*(costly m n (T^A)).card + 6*n ≤ A*n := by
  have ht : 0 < T := by omega
  have hn0 : 0 < n := (show 0 < T^(A+4) by positivity).trans_le hn
  have hl : (0:ℝ) < log T := log_pos (by exact_mod_cast (show 1 < T by omega))
  have hO := occupy_many m hT hA hn
  have hx := (small_parts_lower (A := A) m n hT (by omega)).trans
    (small_parts_upper m hn0 hT hu)
  have h := le_of_mul_le_mul_right hx hl
  apply costly_arithmetic (by omega) hO
  exact_mod_cast h

end E137

namespace E137

open Real Finset

lemma primes_few {R T : ℕ} (ht : 4^R ≤ T) (n : ℕ) :
    R*n.primesLE.card ≤ R*T + n := by
  have hc : n.primesLE.card ≤ T + (medium T n).card := by
    have hs : n.primesLE ⊆ Icc 1 T ∪ medium T n := by
      intro p hp
      obtain ⟨hl,hh⟩ := Nat.mem_primesLE.mp hp
      rcases le_or_gt p T with h | h
      · exact mem_union_left _ (mem_Icc.mpr ⟨hh.pos,h⟩)
      · exact mem_union_right _ (mem_medium.mpr ⟨hl,hh,h⟩)
    simpa using (card_le_card hs).trans (card_union_le _ _)
  have he : (((medium T n).card:ℝ) * R)*log 4 ≤ (n:ℝ)*log 4 := calc
    _ = ∑ _p ∈ medium T n, (R:ℝ)*log 4 := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ p ∈ medium T n, log p := by
      apply sum_le_sum
      intro p hp
      rw [← log_pow]
      apply log_le_log (by positivity)
      exact_mod_cast ht.trans (mem_medium.mp hp).2.2.le
    _ ≤ ∑ p ∈ n.primesLE, log p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => log_natCast_nonneg p)
    _ ≤ _ := theta_bound n
  have hg : (medium T n).card * R ≤ n := by
    exact_mod_cast le_of_mul_le_mul_right he (log_pos (by norm_num : (1:ℝ) < 4))
  apply (Nat.mul_le_mul_left _ hc).trans
  rw [mul_add,mul_comm R (medium T n).card]
  exact Nat.add_le_add_left hg _

lemma smooth_arithmetic {n T Q k M H : ℕ} (ht : 1 ≤ T) (hh : T ≤ H)
    (hl : (16+64*k)*M ≤ T) (hu : T*H ≤ n)
    (hp : 8*M*Q ≤ 8*M*T + n) :
    M * (2*(Q+1)+16*k*H) ≤ n := by
  have h1 := Nat.mul_le_mul_left (8*M) hh
  have h2 := Nat.mul_le_mul_left (8*M) (ht.trans hh)
  have h3 := (Nat.mul_le_mul_right H hl).trans hu
  nlinarith only [h1,h2,h3,hp,Nat.zero_le n]

def boxWeight (A : ℕ) := A*(A+1)^2

def graphScale (A : ℕ) := 2^(A+4) + 64 + 4^(8*boxWeight A) +
  (16+64*walkLength A)*boxWeight A

def graphCut (A : ℕ) := graphScale A ^ (A+4)
def graphHeight (A : ℕ) := highExponent (2*walkLength A)

open Classical in
noncomputable def smoothRows (m n H : ℕ) :=
  (Ioc m (m+n)).filter (SmallKernel n H)

lemma smooth_few {m n T A : ℕ} (ht : graphScale A ≤ T)
    (hn : T^(A+4) ≤ n) (hm : n^(graphHeight A) ≤ m) :
    A*(smoothRows m n (T^A)).card ≤ n := by
  classical
  have h64 : 64 ≤ T := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans ht))
  have h0 : 0 < T := by omega
  have htn := (Nat.le_self_pow (by omega : A+4 ≠ 0) T).trans hn
  have hf := free_block (L := 2*walkLength A) (by omega : 2 ≤ n) hm
  have hs := smooth_count (n := n) (T := T) (by omega) hf
    (smoothRows m n (T^A)) (filter_subset _ _) (fun x h => (mem_filter.mp h).2)
  apply (Nat.mul_le_mul_left A hs).trans
  rw [← mul_assoc]
  have h4 : 4^(8*boxWeight A) ≤ T := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans ht)
  have hprod : T * T^(A+2) ≤ n := by
    rw [mul_comm,← pow_succ]
    exact (Nat.pow_le_pow_right h0 (by omega)).trans hn
  apply smooth_arithmetic (by omega) (Nat.le_self_pow (by omega) _) _ hprod (primes_few h4 n)
  exact (Nat.le_add_left _ _).trans ht

end E137

namespace E137

open Finset Filter

/-- A prime above n in the odd part of x, also dividing its square root part. -/
def PrivateCube (n x : ℕ) : Prop :=
  ∃ c a p : ℕ, x = c*a^2 ∧ Squarefree c ∧ n < p ∧ p.Prime ∧ p ∣ c ∧ p ∣ a

open Classical in
noncomputable def cubeRows (m n : ℕ) :=
  (Ioc m (m+n)).filter (PrivateCube n)

lemma PrivateCube.cube {n x : ℕ} (h : PrivateCube n x) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ p^3 ∣ x := by
  obtain ⟨c,a,p,he,_,hl,hp,hd,ha⟩ := h
  refine ⟨p,hl,hp,?_⟩
  rw [he,show p^3 = p*p^2 by ring]
  exact mul_dvd_mul hd (pow_dvd_pow_of_dvd ha 2)

lemma smooth_of_no_cube {n x H : ℕ} (hx : 0 < x)
    (hb : part n.primesLE x ≤ H^2) (hw : ¬ Witness n x)
    (hno : ¬ PrivateCube n x) : SmallKernel n H x := by
  obtain ⟨s,a,hs,_,he,hsq⟩ := Nat.sq_mul_squarefree_of_pos hx
  have he' : x = s*a^2 := by rw [← he,mul_comm]
  have hsd : s ∣ x := ⟨_,he'⟩
  have hl (p) (hp : p ∈ s.primeFactors) : p ≤ n := by
    obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra hb
    apply hno
    refine ⟨s,a,p,he',hsq,by omega,hpp,hdiv,?_⟩
    by_contra hpna
    have hpx : p^2 ∣ x := by
      by_contra hh
      exact hw ⟨p,by omega,hpp,hdiv.trans hsd,hh⟩
    rw [← he] at hpx
    have hcop := ((hpp.coprime_iff_not_dvd.mpr hpna).pow_left 2).pow_right 2
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hpp)
      (by simpa only [sq] using hcop.dvd_of_dvd_mul_left hpx)
  refine ⟨s,a,hs,?_,hl,he'⟩
  apply le_trans _ hb
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  apply prod_bound (fun _ hp => Nat.prime_of_mem_primesLE hp)
  intro p hp
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨Nat.mem_primesLE.mpr ⟨hl p hp,hq⟩,hd.trans hsd⟩

lemma cover_cube (m n H : ℕ) :
    n ≤ (costly m n H).card + (smoothRows m n H).card +
      (hits m n).card + (cubeRows m n).card := by
  classical
  let C := costly m n H
  let S := smoothRows m n H
  let B := hits m n
  let R := cubeRows m n
  have hs : Ioc m (m+n) ⊆ C ∪ S ∪ B ∪ R := by
    intro x h
    by_cases hc : PrivateCube n x
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hc⟩)
    apply mem_union_left
    by_cases hw : Witness n x
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hw⟩)
    apply mem_union_left
    by_cases hb : H^2 < part n.primesLE x
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hb⟩)
    have hx : 0 < x := Nat.zero_lt_of_lt (mem_Ioc.mp h).1
    exact mem_union_right _ (mem_filter.mpr ⟨h,smooth_of_no_cube hx (le_of_not_gt hb) hw hc⟩)
  have he : (Ioc m (m+n)).card = n := by simp
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_union_le (C ∪ S) B
  have h3 := card_union_le C S
  change n ≤ C.card + S.card + B.card + R.card
  omega

lemma major_arithmetic {A n C S B R : ℕ}
    (h : n ≤ C+S+B+R) (hc : 2*A*C+6*n ≤ A*n) (hs : A*S ≤ n)
    (hb : 2*A*B ≤ n) : (A+3)*n ≤ 2*A*R := by
  have hh := Nat.mul_le_mul_left (2*A) h
  simp only [mul_add,mul_assoc] at hh hc hb
  rw [add_mul,mul_assoc]
  omega

/-- Uniform in m at high polynomial height. Either many rows have an
exclusive exponent-one prime or strictly more than half of all rows
have an exclusive odd-valuation prime of multiplicity at least three. -/
theorem majority {m n A : ℕ} (hA : 128*(4^16)*2 ≤ A)
    (hn : graphCut A ≤ n) (hm : n^(graphHeight A) ≤ m) :
    n < 2*A*(hits m n).card ∨ (A+3)*n ≤ 2*A*(cubeRows m n).card := by
  have hM : 2^(A+4) ≤ graphScale A := (Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨T,ht,hl,hu⟩ := scale_exists (by omega : 0 < A+4) hn hM
  have h64 : 64 ≤ T := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans ht))
  by_cases hh : n < 2*A*(hits m n).card
  · exact Or.inl hh
  exact Or.inr (major_arithmetic (cover_cube m n (T^A))
    (costly_bound m h64 hA hl hu) (smooth_few ht hl hm) (le_of_not_gt hh))

open Classical in
noncomputable def cubePairs (m n : ℕ) :=
  (cubeRows m n).filter (fun x => x+1 ∈ cubeRows m n)

lemma pair_lower (m n : ℕ) :
    2*(cubeRows m n).card ≤ n + 1 + (cubePairs m n).card := by
  classical
  let R := cubeRows m n
  let Q := R.image (fun x => x+1)
  have he : Q.card = R.card := card_image_of_injective _ (fun x y h => Nat.succ.inj h)
  have hs : Q ∪ R ⊆ Ioc m (m+(n+1)) := by
    intro x hx
    apply mem_Ioc.mpr
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hy).1
      omega
    · obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hx).1
      omega
  have hp : Q ∩ R ⊆ (cubePairs m n).image (fun x => x+1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h1
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h2⟩,rfl⟩
  have h1 := (card_le_card hp).trans card_image_le
  have h2 := card_le_card hs
  have h3 := card_union_add_card_inter Q R
  have hh : (Ioc m (m+(n+1))).card = n+1 := by simp
  change 2*R.card ≤ _
  omega

theorem majority_pairs {m n A : ℕ} (hA : 128*(4^16)*2 ≤ A) (ha : A ≤ n)
    (hn : graphCut A ≤ n) (hm : n^(graphHeight A) ≤ m)
    (hh : 2*A*(hits m n).card ≤ n) :
    (A+3)*n ≤ 2*A*(cubeRows m n).card ∧ 2*n ≤ A*(cubePairs m n).card := by
  have h := (majority hA hn hm).resolve_left (not_lt.mpr hh)
  refine ⟨h,?_⟩
  have hx := Nat.mul_le_mul_left A (pair_lower m n)
  rw [mul_left_comm,mul_add,mul_add,mul_one] at hx
  rw [add_mul,mul_assoc] at h
  omega

end E137

namespace E137

/-- Two real numbers are the roots of a common monic quadratic over ℤ. -/
def QuadraticPair (u v : ℝ) : Prop :=
  ∃ a b : ℤ, u+v = a ∧ u*v = b

lemma integer_abs {x : ℝ} (h : x ≠ 0) {a : ℤ} (he : x = a) : 1 ≤ |x| := by
  have ha : a ≠ 0 := by intro hh; rw [he,hh,Int.cast_zero] at h; contradiction
  rw [he]
  exact_mod_cast Int.one_le_abs ha

lemma small_gap_aux {x y R : ℝ} (hx : x ≠ 0) (hR : 1 ≤ R) (hy : |y| ≤ R)
    (hs : ∃ a : ℤ, x+y = a) (hp : ∃ b : ℤ, x*y = b) : 1 ≤ |x| *R := by
  by_cases h : y = 0
  · obtain ⟨a,ha⟩ := hs
    rw [h,add_zero] at ha
    exact one_le_mul_of_one_le_of_one_le (integer_abs hx ha) hR
  · obtain ⟨b,hb⟩ := hp
    have hh := integer_abs (mul_ne_zero hx h) hb
    rw [abs_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

lemma between {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ H)
    (hb' : b ≤ H) : |a-b| ≤ H := by rw [abs_sub_le_iff]; constructor <;> linarith

lemma quadratic_gap {u r v s H : ℝ} (hu : QuadraticPair u r)
    (hv : QuadraticPair v s) (hH : 1 ≤ H)
    (hu' : u ≤ H) (hv' : v ≤ H) (hr : 0 ≤ r) (hr' : r ≤ H)
    (hs : 0 ≤ s) (hsv : s ≤ v) (hlt : v < u) : 1 ≤ (u-v)*H^3 := by
  obtain ⟨a,b,ha,hb⟩ := hu
  obtain ⟨c,d,hc,hd⟩ := hv
  have hx := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (hsv.trans_lt hlt))
  have hy : |(r-v)*(r-s)| ≤ H^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (between hr (hs.trans hsv) hr' hv') (between hr hs hr' (hsv.trans hv'))
      (abs_nonneg _) (by linarith)
  have he : ∃ m : ℤ, (u-v)*(u-s)+(r-v)*(r-s) = m := by
    refine ⟨a^2-2*b-c*a+2*d,?_⟩
    push_cast
    rw [← ha,← hb,← hc,← hd]
    ring
  have hp : ∃ m : ℤ, (u-v)*(u-s)*((r-v)*(r-s)) = m := by
    refine ⟨b^2-b*a*c+b*(c^2-2*d)+a^2*d-a*c*d+d^2,?_⟩
    push_cast
    rw [← ha,← hb,← hc,← hd]
    ring
  have hh := small_gap_aux hx.ne' (one_le_pow₀ hH) hy he hp
  rw [abs_of_pos hx] at hh
  apply hh.trans
  have hpos := mul_nonneg (sub_nonneg.mpr hlt.le)
    (mul_nonneg (show 0 ≤ H-(u-s) by linarith) (sq_nonneg H))
  linarith only [hpos]

noncomputable def tr (x : ℝ) := x+x⁻¹
def IntegralTrace (x : ℝ) := ∃ a : ℤ, tr x = a

lemma trace_pair {a b : ℝ} (ha : IntegralTrace a) (hb : IntegralTrace b)
    (ha0 : 0 < a) (hb0 : 0 < b) : QuadraticPair (tr (a*b)) (tr (a/b)) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨u*v,u^2+v^2-4,?_,?_⟩
  · push_cast
    rw [← hu,← hv]
    unfold tr
    field_simp
    ring
  · push_cast
    rw [← hu,← hv]
    unfold tr
    field_simp
    ring

lemma trace_compare {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    0 ≤ tr (a/b) ∧ tr (a/b) ≤ tr (a*b) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have h1 : 0 ≤ a^2-1 := by nlinarith
  have h2 : 0 ≤ b^2-1 := by nlinarith
  unfold tr
  constructor
  · positivity
  · field_simp
    nlinarith only [mul_nonneg h1 h2]

lemma trace_upper {H a b : ℝ} (hH : 2 ≤ H) (ha : 1 < a) (hb : 1 < b)
    (ha' : a ≤ H) (hb' : b ≤ H) : tr (a*b) ≤ H^3 := by
  have hb0 : 0 < b := by linarith
  have hi := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ha.le hb.le)
  have hm := mul_le_mul ha' hb' hb0.le (by linarith)
  unfold tr
  nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg H)]

lemma trace_lt {x y : ℝ} (hy : 1 < y) (h : y < x) :
    tr y < tr x ∧ tr x - tr y ≤ x-y := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hp : 1 < x*y := by nlinarith
  unfold tr
  constructor
  · field_simp
    nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hp)]
  · linarith only [inv_anti₀ hy0 h.le]

lemma unit_product_gap {H a b c d : ℝ} (hH : 2 ≤ H)
    (ha : 1 < a) (ha' : a ≤ H) (hta : IntegralTrace a)
    (hb : 1 < b) (hb' : b ≤ H) (htb : IntegralTrace b)
    (hc : 1 < c) (hc' : c ≤ H) (htc : IntegralTrace c)
    (hd : 1 < d) (hd' : d ≤ H) (htd : IntegralTrace d)
    (h : c*d < a*b) : 1 ≤ (a*b-c*d)*H^9 := by
  have h1 := trace_pair hta htb (by linarith) (by linarith)
  have h2 := trace_pair htc htd (by linarith) (by linarith)
  have h3 := trace_compare ha hb
  have h4 := trace_compare hc hd
  have h5 := trace_upper hH ha hb ha' hb'
  have h6 := trace_upper hH hc hd hc' hd'
  have h7 := trace_lt (by nlinarith : 1 < c*d) h
  have hH1 : 1 ≤ H := by linarith
  have hh := quadratic_gap h1 h2 (one_le_pow₀ hH1) h5 h6 h3.1 (h3.2.trans h5)
    h4.1 h4.2 h7.1
  rw [← pow_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h7.2 (by positivity))

end E137

namespace E137

structure RootAt (x n e : ℝ) (p : ℕ) (d r : ℝ) : Prop where
  pos : 1 < r
  trace : IntegralTrace r
  lo : 1 ≤ d
  hi : d ≤ n
  eq : d * (tr (r^p)-2*e) = 4*x

namespace RootAt

variable {x n e : ℝ} {p : ℕ} {a b c d A B C D H : ℝ}

lemma bounds (ha : RootAt x n e p a A) (he : e^2 = 1) :
    4*x-3*n ≤ a*A^p ∧ a*A^p ≤ 4*x+3*n := by
  have he1 : -1 ≤ e := by nlinarith
  have he2 : e ≤ 1 := by nlinarith
  have ha0 : 0 ≤ a := by linarith [ha.lo]
  have hi := inv_le_one_of_one_le₀ (one_le_pow₀ (n := p) ha.pos.le)
  have heq := ha.eq
  unfold tr at heq
  have hA := ha.pos
  have h1 := mul_nonneg ha0 (show 0 ≤ (A^p)⁻¹ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hi ha0
  have h3 := mul_le_mul_of_nonneg_left he1 ha0
  have h4 := mul_le_mul_of_nonneg_left he2 ha0
  constructor <;> linarith only [heq,h1,h2,h3,h4,ha.hi,ha0]

lemma size (ha : RootAt x n e p a A) (he : e^2 = 1) (hp : 32 ≤ p)
    (hn : n ≤ x) (hx : 0 ≤ x) : A^32 ≤ 8*x := by
  have hA := ha.pos
  have hl := mul_le_mul_of_nonneg_right ha.lo (show 0 ≤ A^p by positivity)
  apply (pow_le_pow_right₀ hA.le hp).trans
  linarith only [hl,(ha.bounds he).2,hn,hx]

lemma product (ha : RootAt x n e p a A) (hb : RootAt x n e p b B)
    (he : e^2 = 1) (hn : 0 ≤ n) (hx : n ≤ x) :
    (4*x-3*n)^2 ≤ a*b*(A*B)^p ∧ a*b*(A*B)^p ≤ (4*x+3*n)^2 := by
  obtain ⟨hl1,hu1⟩ := ha.bounds he
  obtain ⟨hl2,hu2⟩ := hb.bounds he
  have h1 : 0 ≤ 4*x-3*n := by linarith
  rw [mul_pow,mul_mul_mul_comm,sq,sq]
  exact ⟨mul_le_mul hl1 hl2 h1 (h1.trans hl1),
    mul_le_mul hu1 hu2 (h1.trans hl2) ((h1.trans hl1).trans hu1)⟩

lemma grow {u v : ℝ} (h : v < u) (hv : 0 < v) (hv' : v ≤ H^2)
    (hg : 1 ≤ (u-v)*H^9) (hp : 0 < p) (hH : 1 ≤ H) :
    v^p ≤ (u^p-v^p)*H^11 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hu := hv.trans h
  have h1 := pow_le_pow_left₀ hv.le h.le j
  have h2 : (u-v)*v^j ≤ u^(j+1)-v^(j+1) := by
    rw [pow_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h1 hu.le]
  calc
    _ = v^j*v := pow_succ _ _
    _ ≤ v^j*H^2 := mul_le_mul_of_nonneg_left hv' (by positivity)
    _ ≤ v^j*H^2*((u-v)*H^9) := le_mul_of_one_le_right (by positivity) hg
    _ = (u-v)*v^j*H^11 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

lemma close (ha : RootAt x n e p a A) (hb : RootAt x n e p b B)
    (hc : RootAt x n e p c C) (hd : RootAt x n e p d D)
    (he : e^2 = 1) (hn : 64 ≤ n) (hx : n ≤ x) (hp : 0 < p)
    (hH : n ≤ H) (hX : H^32 ≤ 8*x)
    (hA : A ≤ H) (hB : B ≤ H) (hC : C ≤ H) (hD : D ≤ H)
    (hab : a*b = c*d) : A*B ≤ C*D := by
  by_contra! h
  have hH' : 1 ≤ H := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hx0 : 0 < x := by linarith
  have hC0 : 0 < C := by linarith [hc.pos]
  have hD0 : 0 < D := by linarith [hd.pos]
  have hV : 0 < C*D := by positivity
  have hV' : C*D ≤ H^2 := by rw [sq]; exact mul_le_mul hC hD hD0.le (by linarith)
  have hgap := unit_product_gap (by linarith : 2 ≤ H)
    ha.pos hA ha.trace hb.pos hB hb.trace hc.pos hC hc.trace hd.pos hD hd.trace h
  have hpow := grow h hV hV' hgap hp hH'
  have hu := (ha.product hb he hn0 hx).2
  rw [hab] at hu
  have hl := (hc.product hd he hn0 hx).1
  have hdist : c*d*((A*B)^p-(C*D)^p) ≤ 48*x*H := by
    linarith only [hu,hl,mul_le_mul_of_nonneg_left hH hx0.le]
  have hcd := one_le_mul_of_one_le_of_one_le hc.lo hd.lo
  have hh : x^2 ≤ 48*x*H^12 := calc
    _ ≤ (4*x-3*n)^2 := pow_le_pow_left₀ hx0.le (by linarith) _
    _ ≤ c*d*(C*D)^p := hl
    _ ≤ c*d*(((A*B)^p-(C*D)^p)*H^11) :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    _ = c*d*((A*B)^p-(C*D)^p)*H^11 := by ring
    _ ≤ 48*x*H*H^11 := mul_le_mul_of_nonneg_right hdist (by positivity)
    _ = _ := by ring
  have hp' : x ≤ 48*H^12 := by
    apply le_of_mul_le_mul_left _ hx0
    linarith only [hh]
  have h20 : 384 < H^20 := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ hH' (by decide : 2 ≤ 20))
    nlinarith
  have hno := mul_lt_mul_of_pos_left h20 (show 0 < H^12 by positivity)
  rw [← pow_add] at hno
  norm_num only [show (12:ℕ)+20=32 by decide] at hno
  linarith only [hno,hX,hp']

end RootAt

end E137

namespace E137

namespace RootAt

variable {x n e : ℝ} {p : ℕ} {a b c d A B C D : ℝ}

lemma times_square (ha : RootAt x n e p a A) (he : e^2 = 1) :
    a*(A^p-e)^2 = 4*x*A^p := by
  have ha0 := ha.pos
  have hh : (tr (A^p)-2*e)*A^p = (A^p-e)^2 := by
    unfold tr
    rw [sub_mul,add_mul,inv_mul_cancel₀ (by positivity)]
    linarith only [he]
  rw [← hh,← mul_assoc,ha.eq]

lemma shift_positive (ha : RootAt x n e p a A) (he : e^2 = 1) (hp : 0 < p) :
    0 < A^p-e := by
  have hh : e ≤ 1 := by nlinarith
  exact sub_pos.mpr (hh.trans_lt (one_lt_pow₀ ha.pos hp.ne'))

lemma same (ha : RootAt x n e p a A) (hb : RootAt x n e p b B)
    (hx : 0 < x) (h : A^p = B^p) : a = b := by
  have he := ha.eq
  rw [h] at he
  have ht : tr (B^p)-2*e ≠ 0 := by
    intro hy
    rw [hy,mul_zero] at he
    linarith
  exact mul_right_cancel₀ ht (he.trans hb.eq.symm)

lemma same_product (ha : RootAt x n e p a A) (hb : RootAt x n e p b B)
    (hc : RootAt x n e p c C) (hd : RootAt x n e p d D)
    (he : e^2 = 1) (hp : 0 < p) (hx : 0 < x)
    (hab : a*b = c*d) (hu : A*B = C*D) : a = c ∨ a = d := by
  have hm : A^p*B^p = C^p*D^p := by rw [← mul_pow,hu,mul_pow]
  have h1 : ((A^p-e)*(B^p-e))^2 = ((C^p-e)*(D^p-e))^2 := by
    have hcd : 0 < c*d := lt_of_lt_of_le zero_lt_one
      (one_le_mul_of_one_le_of_one_le hc.lo hd.lo)
    apply mul_left_cancel₀ hcd.ne'
    calc
      _ = a*(A^p-e)^2*(b*(B^p-e)^2) := by rw [← hab,mul_pow]; ring
      _ = (4*x)^2*(A^p*B^p) := by rw [ha.times_square he,hb.times_square he]; ring
      _ = c*(C^p-e)^2*(d*(D^p-e)^2) := by
        rw [hm,hc.times_square he,hd.times_square he]; ring
      _ = _ := by rw [mul_pow]; ring
  have hn := mul_pos (ha.shift_positive he hp) (hb.shift_positive he hp)
  have hn' := mul_pos (hc.shift_positive he hp) (hd.shift_positive he hp)
  have h2 : (A^p-e)*(B^p-e) = (C^p-e)*(D^p-e) := by
    exact (sq_eq_sq₀ hn.le hn'.le).mp h1
  have he0 : e ≠ 0 := by intro hh; rw [hh] at he; norm_num at he
  have hs : A^p+B^p = C^p+D^p := by
    apply mul_left_cancel₀ he0
    linarith only [h2,hm]
  have hz : (A^p-C^p)*(A^p-D^p) = 0 := by
    linarith only [congrArg (fun z => A^p*z) hs,hm]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (ha.same hc hx (sub_eq_zero.mp h))
  · exact Or.inr (ha.same hd hx (sub_eq_zero.mp h))

lemma max_bound {u v z : ℝ} (hu : u^32 ≤ z) (hv : v^32 ≤ z) :
    (max u v)^32 ≤ z := by
  rcases le_total u v with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- At fixed x, sign and exponent p, the allowed divisors form a
multiplicative Sidon set. -/
theorem sidon (ha : RootAt x n e p a A) (hb : RootAt x n e p b B)
    (hc : RootAt x n e p c C) (hd : RootAt x n e p d D)
    (he : e^2 = 1) (hn : 64 ≤ n) (hx : n^32 ≤ x) (hp : 32 ≤ p)
    (hab : a*b = c*d) : a = c ∨ a = d := by
  let H := max n (max A (max B (max C D)))
  have hn0 : 1 ≤ n := by linarith
  have hnx : n ≤ x := (le_self_pow₀ hn0 (by decide : 32 ≠ 0)).trans hx
  have hx0 : 0 < x := by linarith
  have hpow : H^32 ≤ 8*x := max_bound (by linarith)
    (max_bound (ha.size he hp hnx hx0.le) (max_bound (hb.size he hp hnx hx0.le)
      (max_bound (hc.size he hp hnx hx0.le) (hd.size he hp hnx hx0.le))))
  have hmn : n ≤ H := le_max_left _ _
  have h1 : max A (max B (max C D)) ≤ H := le_max_right _ _
  have hA := (le_max_left _ _).trans h1
  have h2 := (le_max_right _ _).trans h1
  have hB := (le_max_left _ _).trans h2
  have h3 := (le_max_right _ _).trans h2
  have hC := (le_max_left _ _).trans h3
  have hD := (le_max_right _ _).trans h3
  have hp0 : 0 < p := by omega
  apply ha.same_product hb hc hd he hp0 hx0 hab
  exact le_antisymm (ha.close hb hc hd he hn hnx hp0 hmn hpow hA hB hC hD hab)
    (hc.close hd ha hb he hn hnx hp0 hmn hpow hC hD hA hB hab.symm)

end RootAt

end E137

namespace E137

open Pell Pell.Solution₁

/-- Exceptional scales are those for which the associated Pell solution
can have exponent divisible by p. -/
def Exceptional (n x p : ℕ) (e : ℝ) (d : ℕ) : Prop :=
  ∃ r : ℝ, RootAt x n e p d r

def ProductSidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a*b = c*d → a = c ∨ a = d

lemma exceptional_sidon {n x p : ℕ} {e : ℝ} (he : e^2 = 1)
    (hn : 64 ≤ n) (hx : n^32 ≤ x) (hp : 32 ≤ p)
    {S : Finset ℕ} (hS : ∀ d ∈ S, Exceptional n x p e d) :
    ProductSidon S := by
  intro a ha b hb c hc d hd hab
  obtain ⟨A,hA⟩ := hS a ha
  obtain ⟨B,hB⟩ := hS b hb
  obtain ⟨C,hC⟩ := hS c hc
  obtain ⟨D,hD⟩ := hS d hd
  have hh := hA.sidon hB hC hD he (by exact_mod_cast hn) (by exact_mod_cast hx)
    hp (by exact_mod_cast hab)
  exact_mod_cast hh

lemma unit_trace {r : ℝ} (hr : 0 < r) (j : ℕ) :
    tr (r^(j+2)) = tr r * tr (r^(j+1)) - tr (r^j) := by
  unfold tr
  rw [pow_succ,pow_succ]
  field_simp
  ring

lemma pell_trace {D : ℤ} (a : Solution₁ D) (ha : 1 < a.x) :
    ∃ r : ℝ, 1 < r ∧ IntegralTrace r ∧ ∀ j : ℕ, tr (r^j) = 2*((a^j).x:ℝ) := by
  let t : ℝ := a.x
  let z := Real.sqrt (t^2-1)
  have ht : 1 < t := by unfold t; exact_mod_cast ha
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hs : z^2 = t^2-1 := Real.sq_sqrt (by nlinarith)
  let r := t+z
  have hr : 1 < r := by unfold r; linarith
  have he : tr r = 2*t := by
    have hh : r⁻¹ = t-z := by
      apply inv_eq_of_mul_eq_one_right
      unfold r
      linarith only [hs]
    unfold tr
    rw [hh]
    unfold r
    ring
  refine ⟨r,hr,⟨2*a.x,by push_cast; exact he⟩,?_⟩
  intro j
  induction j using Nat.twoStepInduction with
  | zero => simp [tr]; norm_num
  | one => rw [pow_one,pow_one]; exact he
  | more j h0 h1 =>
    rw [unit_trace (by linarith : 0 < r),h1,h0,he,pell_rec]
    unfold t
    push_cast
    ring

lemma exceptional_of_index {D : ℤ} {n x p d k : ℕ} {e : ℝ} {a : Solution₁ D}
    (ha : 1 < a.x) (hk : 0 < k) (hpk : p ∣ k)
    (hd : 0 < d) (hdn : d ≤ n) (he : d*(2*((a^k).x:ℝ)-2*e) = 4*x) :
    Exceptional n x p e d := by
  obtain ⟨j,rfl⟩ := hpk
  have hj := Nat.pos_of_mul_pos_left hk
  have hm : StrictMono (fun i : ℕ => (a^i).x) :=
    strictMono_nat_of_lt_succ (fun i => (pell_monotone ha i).2)
  have ha' : 1 < (a^j).x := by simpa using hm hj
  obtain ⟨r,hr,ht,hu⟩ := pell_trace (a^j) ha'
  refine ⟨r,hr,ht,by exact_mod_cast hd,by exact_mod_cast hdn,?_⟩
  rw [hu,← pow_mul,mul_comm j p]
  exact he

end E137

namespace E137

open Finset

def factorsOf (P : Finset ℕ) := P.powerset.image fun S => ∏ p ∈ S, p
def multTable (S : Finset ℕ) := (S ×ˢ S).image fun t => t.1*t.2

lemma mem_multTable {S : Finset ℕ} {x : ℕ} :
    x ∈ multTable S ↔ ∃ a ∈ S, ∃ b ∈ S, a*b = x := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

lemma mem_factorsOf {P : Finset ℕ} {x : ℕ} :
    x ∈ factorsOf P ↔ ∃ S ⊆ P, (∏ p ∈ S, p) = x := by
  simp only [factorsOf,mem_image,mem_powerset]

lemma factor_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hd : d ∈ factorsOf P) : 0 < d := by
  obtain ⟨S,hS,rfl⟩ := mem_factorsOf.mp hd
  exact prod_pos fun p hp => (hP p (hS hp)).pos

lemma factor_dvd {P : Finset ℕ} {d : ℕ} (hd : d ∈ factorsOf P) :
    d ∣ ∏ p ∈ P, p := by
  obtain ⟨S,hS,rfl⟩ := mem_factorsOf.mp hd
  exact prod_dvd_prod_of_subset _ _ id hS

lemma factor_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hd : d ∈ factorsOf P) : d ≤ ∏ p ∈ P, p :=
  Nat.le_of_dvd (prod_pos fun p hp => (hP p hp).pos) (factor_dvd hd)

lemma factor_insert {P : Finset ℕ} {p x : ℕ} (hx : x ∈ factorsOf (insert p P)) :
    ∃ a ∈ factorsOf P, x = a ∨ x = p*a := by
  obtain ⟨S,hS,rfl⟩ := mem_factorsOf.mp hx
  by_cases h : p ∈ S
  · have hs : S.erase p ⊆ P := by
      intro q hq
      obtain ⟨h1,h2⟩ := mem_erase.mp hq
      exact (mem_insert.mp (hS h2)).resolve_left h1
    exact ⟨_,mem_factorsOf.mpr ⟨_,hs,rfl⟩,Or.inr (mul_prod_erase _ id h).symm⟩
  · have hs : S ⊆ P := by
      intro q hq
      exact (mem_insert.mp (hS hq)).resolve_left (fun e => h (e ▸ hq))
    exact ⟨_,mem_factorsOf.mpr ⟨_,hs,rfl⟩,Or.inl rfl⟩

lemma multTable_bound (P : Finset ℕ) :
    (multTable (factorsOf P)).card ≤ 3^P.card := by
  induction P using Finset.induction_on with
  | empty => simp [multTable,factorsOf]
  | @insert p P hp ih =>
    let T := multTable (factorsOf P)
    let T1 := T.image (p*·)
    let T2 := T.image (p^2*·)
    have hs : multTable (factorsOf (insert p P)) ⊆ T ∪ T1 ∪ T2 := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_multTable.mp hx
      obtain ⟨c,hc,h1⟩ := factor_insert ha
      obtain ⟨d,hd,h2⟩ := factor_insert hb
      have hh : c*d ∈ T := mem_multTable.mpr ⟨c,hc,d,hd,rfl⟩
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hh)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hh,by ring⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hh,by ring⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨_,hh,by ring⟩)
    have h1 := (card_le_card hs).trans (card_union_le _ _)
    have h2 := card_union_le T T1
    have h3 : T1.card ≤ T.card := card_image_le
    have h4 : T2.card ≤ T.card := card_image_le
    change T.card ≤ _ at ih
    rw [card_insert_of_notMem hp,pow_succ]
    omega

lemma sidon_size {S P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (hs : S ⊆ factorsOf P)
    (h : ProductSidon S) : S.card^2 ≤ 2*3^P.card := by
  let f := fun z : ℕ × ℕ => (decide (z.1 ≤ z.2),z.1*z.2)
  have hc : (S ×ˢ S).card ≤ ((univ : Finset Bool) ×ˢ multTable (factorsOf P)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact mem_product.mpr ⟨mem_univ _,mem_multTable.mpr ⟨a,hs ha,b,hs hb,rfl⟩⟩
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨hc,hd⟩ := mem_product.mp hcd
      simp only [f,Prod.mk.injEq,decide_eq_decide] at he
      have ha0 := factor_pos hp (hs ha)
      have hh : a*b = c*d := he.2
      rcases h a ha b hb c hc d hd hh with rfl | rfl
      · exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha0 hh)
      · rw [mul_comm c a] at hh
        have hbc := Nat.eq_of_mul_eq_mul_left ha0 hh
        exact Prod.ext (by omega) (by omega)
  rw [card_product,card_product,Finset.card_univ,Fintype.card_bool] at hc
  rw [sq]
  exact hc.trans (Nat.mul_le_mul_left _ (multTable_bound P))

lemma sidon_real {S P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (hs : S ⊆ factorsOf P)
    (h : ProductSidon S) : (S.card:ℝ) ≤ 2*(7/4:ℝ)^P.card := by
  apply le_of_sq_le_sq _ (by positivity)
  have h1 : (S.card:ℝ)^2 ≤ 2*3^P.card := by exact_mod_cast sidon_size hp hs h
  apply h1.trans
  rw [mul_pow,← pow_mul,mul_comm P.card,pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    (by norm_num)

end E137

namespace E137

open Finset

def primeSlice (P : Finset ℕ) (x : ℕ) := P.filter (fun p => p ∣ x)
noncomputable def factorMass (P : Finset ℕ) (t : ℝ) :=
  ∏ p ∈ P, (1+t*(p:ℝ)⁻¹)

lemma factorMass_one (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    factorMass P 1 = ∑ d ∈ factorsOf P, (d:ℝ)⁻¹ := by
  have hi : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) P.powerset := by
    intro S hS T hT he
    have hu := Nat.primeFactors_prod (s := S) (fun p h => hp p (mem_powerset.mp hS h))
    have hv := Nat.primeFactors_prod (s := T) (fun p h => hp p (mem_powerset.mp hT h))
    exact hu.symm.trans ((congrArg Nat.primeFactors he).trans hv)
  unfold factorMass factorsOf
  rw [sum_image hi,prod_one_add]
  simp [prod_inv_distrib]

lemma slice_one {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {x : ℕ} (hx : 0 < x) :
    (7/4:ℝ)^(primeSlice P x).card ≤
    ∑ S ∈ P.powerset, if (∏ p ∈ S, p) ∣ x then (3/4:ℝ)^S.card else 0 := by
  rw [← sum_filter]
  have hs : (primeSlice P x).powerset ⊆ P.powerset.filter
      (fun S => (∏ p ∈ S, p) ∣ x) := by
    intro S h
    have hS := mem_powerset.mp h
    have hSP : S ⊆ P := hS.trans (filter_subset _ _)
    refine mem_filter.mpr ⟨mem_powerset.mpr hSP,?_⟩
    have hps : S ⊆ x.primeFactors := by
      intro p h
      exact Nat.mem_primeFactors.mpr ⟨hp p (hSP h),(mem_filter.mp (hS h)).2,hx.ne'⟩
    exact (prod_dvd_prod_of_subset _ _ id hps).trans (Nat.prod_primeFactors_dvd x)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  have he := prod_one_add (f := fun _ : ℕ => (3/4:ℝ)) (primeSlice P x)
  simp only [prod_const] at he
  rw [← he]
  exact le_of_eq (by norm_num)

lemma slice_sum {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (m n : ℕ)
    (hn : (∏ p ∈ P, p) ≤ n) :
    (∑ x ∈ Ioc m (m+n), (7/4:ℝ)^(primeSlice P x).card) ≤
    2*(n:ℝ)*factorMass P (3/4) := by
  apply le_trans (sum_le_sum (fun x h => slice_one hp (Nat.zero_lt_of_lt (mem_Ioc.mp h).1))) _
  unfold factorMass
  rw [sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro S hS
  have hsp := mem_powerset.mp hS
  let d := ∏ p ∈ S, p
  have hm : d ∈ factorsOf P := mem_factorsOf.mpr ⟨_,hsp,rfl⟩
  have hd := factor_pos hp hm
  have hdn := (factor_bound hp hm).trans hn
  rw [sum_cond,prod_mul_distrib,prod_const,prod_inv_distrib,← Nat.cast_prod]
  have hh : (((Ioc m (m+n)).filter (fun x => d ∣ x)).card:ℝ) ≤ 2*(n:ℝ)/d :=
    (Nat.cast_le.mpr (multiples_card hd) : _ ≤ (width m n d : ℝ)).trans
      (width_bounds m n d hd hdn).2
  exact (mul_le_mul_of_nonneg_right hh (show 0 ≤ (3/4:ℝ)^S.card by positivity)).trans_eq
    (by unfold d; ring)

lemma mass_pos (P : Finset ℕ) : 1 ≤ factorMass P (3/4) := by
  apply one_le_prod
  intro p hp
  exact le_add_of_nonneg_right (by positivity)

lemma mass_ratio (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (1+mass P/8)*factorMass P (3/4) ≤ factorMass P 1 := by
  induction P using Finset.induction_on with
  | empty => simp [factorMass,mass]
  | @insert p P h ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hpos : (0:ℝ) < p := by exact_mod_cast hp'.pos
    have hle : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp'.pos)
    have h0 : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity
    have h1 := mass_pos P
    have hposF : 0 < factorMass P (3/4) := by linarith
    have h2 := ih (fun q hq => hp q (mem_insert_of_mem hq))
    have h3 : (1+(p:ℝ)⁻¹/8)*(1+3/4*(p:ℝ)⁻¹) ≤ 1+1*(p:ℝ)⁻¹ := by
      nlinarith only [mul_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹) (sub_nonneg.mpr hle),
        (show 0 ≤ (p:ℝ)⁻¹ by positivity)]
    have he : mass (insert p P) = (p:ℝ)⁻¹+mass P := sum_insert h
    have hf (t : ℝ) : factorMass (insert p P) t = (1+t*(p:ℝ)⁻¹)*factorMass P t :=
      prod_insert h
    rw [he,hf,hf]
    calc
      _ ≤ ((1+(p:ℝ)⁻¹/8)*(1+mass P/8))*((1+3/4*(p:ℝ)⁻¹)*factorMass P (3/4)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [mul_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹) h0]
      _ = ((1+(p:ℝ)⁻¹/8)*(1+3/4*(p:ℝ)⁻¹))*((1+mass P/8)*factorMass P (3/4)) := by ring
      _ ≤ _ := mul_le_mul h3 h2 (by positivity) (by positivity)

lemma many_factors (K : ℕ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (K:ℝ)*factorMass P (3/4) < factorMass P 1 := by
  let j := 64*K
  let P := medium 64 (64^(4^j))
  have hp : ∀ p ∈ P, p.Prime := fun p h => (mem_medium.mp h).2.1
  have h : (j:ℝ) ≤ 8*mass P := many_bands (by decide) j
  unfold j at h
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  have hpos := mass_pos P
  exact ⟨P,hp,lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (by linarith))
    (mass_ratio P hp)⟩

end E137

namespace E137

open Pell Pell.Solution₁ Finset

def Mark (n x p : ℕ) : Prop :=
  n < p ∧ p.Prime ∧ ∃ c a : ℕ, x = c*a^2 ∧ Squarefree c ∧ p ∣ c ∧ p ∣ a

open Classical in
noncomputable def mark (n x : ℕ) :=
  if h : ∃ p, Mark n x p then Classical.choose h else 0

lemma mark_spec {n x : ℕ} (h : PrivateCube n x) : Mark n x (mark n x) := by
  classical
  obtain ⟨c,a,p,he,hs,hl,hp,hd,ha⟩ := h
  have hh : ∃ p, Mark n x p := ⟨p,hl,hp,c,a,he,hs,hd,ha⟩
  rw [mark,dif_pos hh]
  exact Classical.choose_spec hh

lemma Mark.dvd {n x p : ℕ} (h : Mark n x p) : p ∣ x := by
  obtain ⟨_,_,c,a,he,_,hd,_⟩ := h
  rw [he]
  exact dvd_mul_of_dvd_left hd _

lemma Mark.scale {n x p d c a : ℕ} (h : Mark n x p) (hd : 0 < d)
    (hdn : d ≤ n) (ha : 0 < a) (he : x = d*(c*a^2)) (hs : Squarefree c) :
    p ∣ c ∧ p ∣ a := by
  obtain ⟨hl,hp,b,r,hx,hb,hb',hr⟩ := h
  have hc : 0 < c := Nat.pos_of_ne_zero hs.ne_zero
  have hr0 : 0 < r := by
    by_contra hn
    have hh : 0 < x := by rw [he]; positivity
    rw [hx,show r = 0 by omega] at hh
    simp at hh
  have hp0 : ¬ p ∣ d := fun h => (not_le_of_gt hl) ((Nat.le_of_dvd hd h).trans hdn)
  have heq : (b*r^2).factorization p = (d*(c*a^2)).factorization p := by rw [← hx,← he]
  rw [Nat.factorization_mul hb.ne_zero (by positivity),
    Nat.factorization_mul hd.ne' (by positivity),
    Nat.factorization_mul hs.ne_zero (by positivity)] at heq
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hp0,Nat.factorization_eq_one_of_squarefree hb hp hb'] at heq
  have hb1 := hs.natFactorization_le_one p
  have hr1 := (hp.dvd_iff_one_le_factorization hr0.ne').mp hr
  rw [hp.dvd_iff_one_le_factorization hs.ne_zero,hp.dvd_iff_one_le_factorization ha.ne']
  omega

/-- Two distinct primes above n, one from each endpoint, surviving together
in the second coordinate of a single fundamental norm-one solution. -/
def Twin (n H z p q : ℕ) : Prop :=
  n < p ∧ n < q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
  p^3 ∣ z ∧ q^3 ∣ z+1 ∧
  ∃ D h : ℕ, Squarefree D ∧ z*(z+1) = D*h^2 ∧ D^3 ≤ n^(4*H)*(z*(z+1)) ∧
    (∃ B : ℕ, 0 < B ∧ B ≤ n^(2*H) ∧ D ∣ B*h) ∧
    p*q ∣ D ∧ ∃ f : Solution₁ (D:ℤ), IsFundamental f ∧ ((p*q:ℕ):ℤ) ∣ f.y ∧
      ∃ k : ℕ, 0 < k ∧ (f^k).x = 2*(z:ℤ)+1 ∧ (f^k).y = 2*(h:ℤ)

lemma make_twin {n H d z p q : ℕ} (hd : 0 < d) (hdn : d ≤ n) (hz : 0 < z)
    (hp : Mark n (d*z) p) (hq : Mark n (d*(z+1)) q)
    (h1 : Controlled n H z) (h2 : Controlled n H (z+1))
    (hL : ¬ Exceptional n (d*z) p 1 d) (hR : ¬ Exceptional n (d*(z+1)) q (-1) d) :
    Twin n H z p q := by
  obtain ⟨c,a,_,ha,he,hc⟩ := Nat.sq_mul_squarefree_of_pos hz
  obtain ⟨b,t,_,ht,hg,hb⟩ := Nat.sq_mul_squarefree_of_pos (Nat.succ_pos z)
  have he1 : z = c*a^2 := he.symm.trans (mul_comm _ _)
  have he2 : z+1 = b*t^2 := hg.symm.trans (mul_comm _ _)
  obtain ⟨hpc,hpa⟩ := hp.scale hd hdn ha (congrArg (d*·) he1) hc
  obtain ⟨hqb,hqt⟩ := hq.scale hd hdn ht (congrArg (d*·) he2) hb
  have hp3 : p^3 ∣ z := by
    rw [he1,show p^3 = p*p^2 by ring]
    exact mul_dvd_mul hpc (pow_dvd_pow_of_dvd hpa _)
  have hq3 : q^3 ∣ z+1 := by
    rw [he2,show q^3 = q*q^2 by ring]
    exact mul_dvd_mul hqb (pow_dvd_pow_of_dvd hqt _)
  have hne : p ≠ q := by
    intro heq
    subst q
    have hh := Nat.dvd_sub hq3 hp3
    have hp1 : p ∣ p^3 := dvd_pow_self p (by decide)
    exact hp.2.1.not_dvd_one (hp1.trans (by simpa using hh))
  have hsize : (c*b)^3 ≤ n^(4*H)*(z*(z+1)) := by
    rw [mul_pow]
    apply (Nat.mul_le_mul (coeff_control hz he1 hc h1)
      (coeff_control (Nat.succ_pos z) he2 hb h2)).trans_eq
    rw [mul_mul_mul_comm,← pow_add,show 2*H+2*H = 4*H by omega]
  obtain ⟨hs,f,hf,k,hk,hfx,hfy⟩ := pell_pair hz he1 he2 hc hb
  have hD : p*q ∣ c*b := mul_dvd_mul hpc hqb
  refine ⟨hp.1,hq.1,hp.2.1,hq.2.1,hne,hp3,hq3,c*b,a*t,hs,?_,hsize,?_,hD,f,hf,?_,
    k,hk,hfx,?_⟩
  · calc
      _ = (c*a^2)*(b*t^2) := congrArg₂ (· * ·) he1 he2
      _ = _ := by ring
  · have hpos : ∀ w : ℕ, 0 < part n.primesLE w :=
      part_pos (fun _ hp => Nat.prime_of_mem_primesLE hp)
    refine ⟨part n.primesLE z * part n.primesLE (z+1),
      Nat.mul_pos (hpos _) (hpos _),?_,?_⟩
    · rw [two_mul,pow_add]
      exact Nat.mul_le_mul h1.2 h2.2
    · rw [mul_mul_mul_comm]
      exact mul_dvd_mul (coeff_div hz he1 hc h1.1) (coeff_div (Nat.succ_pos z) he2 hb h2.1)
  · have hfp : (p:ℤ) ∣ f.y := by
      have hpD := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left hpc b)
      have hpy : (p:ℤ) ∣ (f^k).y := by
        rw [hfy]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpa) _) _
      rcases pell_dvd hp.2.1 f hpD hpy with h | h
      · apply False.elim
        apply hL
        apply exceptional_of_index hf.1 hk h hd hdn
        rw [hfx]
        push_cast
        ring
      exact h
    have hfq : (q:ℤ) ∣ f.y := by
      have hqD := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hqb c)
      have hqy : (q:ℤ) ∣ (f^k).y := by
        rw [hfy]
        exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hqt) _
      rcases pell_dvd hq.2.1 f hqD hqy with h | h
      · apply False.elim
        apply hR
        apply exceptional_of_index hf.1 hk h hd hdn
        rw [hfx]
        push_cast
        ring
      exact h
    have hco := (Nat.coprime_primes hp.2.1 hq.2.1).mpr hne
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hco).mul_dvd hfp hfq
  · rw [hfy,Nat.cast_mul,mul_assoc]

end E137

namespace E137

open Finset

def Lost (n x d : ℕ) (e : ℝ) : Prop :=
  d ∣ x ∧ 32 ≤ mark n x ∧ Exceptional n x (mark n x) e d

open Classical in
noncomputable def losses (m n d : ℕ) (e : ℝ) :=
  (Ioc m (m+n)).filter (fun x => Lost n x d e)

lemma loss_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {n x : ℕ} {e : ℝ}
    (hn : 64 ≤ n) (hx : n^32 ≤ x) (he : e^2 = 1) :
    letI := Classical.decPred (Lost n x · e)
    (((factorsOf P).filter (fun d => Lost n x d e)).card:ℝ) ≤
      2*(7/4:ℝ)^(primeSlice P x).card := by
  classical
  let S := (factorsOf P).filter (fun d => Lost n x d e)
  by_cases hh : S.Nonempty
  · obtain ⟨d,hd⟩ := hh
    have hp := (mem_filter.mp hd).2.2.1
    have hS : S ⊆ factorsOf (primeSlice P x) := by
      intro q hq
      obtain ⟨hm,hdiv,_⟩ := mem_filter.mp hq
      obtain ⟨T,ht,rfl⟩ := mem_factorsOf.mp hm
      refine mem_factorsOf.mpr ⟨T,?_,rfl⟩
      intro p h
      exact mem_filter.mpr ⟨ht h,(dvd_prod_of_mem id h).trans hdiv⟩
    exact sidon_real (fun p h => hP p (mem_filter.mp h).1) hS
      (exceptional_sidon he hn hx hp (fun _ h => (mem_filter.mp h).2.2.2))
  · change (S.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
    positivity

lemma loss_total {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {m n : ℕ} {e : ℝ}
    (hn : 64 ≤ n) (hm : n^32 ≤ m) (hpn : (∏ p ∈ P, p) ≤ n) (he : e^2 = 1) :
    (∑ d ∈ factorsOf P, ((losses m n d e).card:ℝ)) ≤
      4*(n:ℝ)*factorMass P (3/4) := by
  classical
  have heq : ∀ d, ((losses m n d e).card:ℝ) =
      ∑ x ∈ Ioc m (m+n), if Lost n x d e then (1:ℝ) else 0 := by
    intro d
    unfold losses
    rw [sum_cond,mul_one]
  simp_rw [heq]
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ Ioc m (m+n), 2*(7/4:ℝ)^(primeSlice P x).card := by
      apply sum_le_sum
      intro x hx
      rw [sum_cond,mul_one]
      exact loss_bound hp hn (hm.trans (mem_Ioc.mp hx).1.le) he
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (slice_sum hp m n hpn) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (by ring)

end E137

namespace E137

open Finset

lemma from_window {m n d z : ℕ} (hd : 0 < d)
    (hz : z ∈ Ioc (m/d) (m/d+width m n d)) :
    d*z ∈ Ioc m (m+n) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hz
  have hh : m/d + width m n d = (m+n)/d :=
    Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right _ _))
  rw [hh] at hu
  rw [mul_comm]
  exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hl,(Nat.le_div_iff_mul_le hd).mp hu⟩

lemma width_mass {n d : ℕ} (m : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    n ≤ 2*width m n d*d := by
  have hw := width_lower m n d
  have hh : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdn)
  have he := Nat.lt_mul_div_succ n hd
  rw [mul_comm] at he
  exact he.le.trans (Nat.mul_le_mul_right d (by omega))

def BetweenPrime (w n z : ℕ) := ∃ p ∈ n.primesLE, w < p ∧ p ∣ z

open Classical in
noncomputable def betweenRows (b w n : ℕ) :=
  (Ioc b (b+w)).filter (BetweenPrime w n)

lemma between_count (b w n : ℕ) : (betweenRows b w n).card ≤ n.primesLE.card := by
  classical
  have hh : ∀ z ∈ betweenRows b w n, ∃ p ∈ n.primesLE, w < p ∧ p ∣ z :=
    fun z h => (mem_filter.mp h).2
  choose! p hp hl hd using hh
  apply card_le_card_of_injOn p hp
  intro x hx y hy he
  apply unique_multiple (Or.inl (hl x hx).le) (mem_filter.mp hx).1
    (mem_filter.mp hy).1 (hd x hx)
  rw [he]
  exact hd y hy

lemma no_between {w n z p : ℕ} (h : ¬ BetweenPrime w n z) (hp : p.Prime)
    (hl : w < p) (hd : p ∣ z) : n < p := by
  by_contra hb
  exact h ⟨p,Nat.mem_primesLE.mpr ⟨le_of_not_gt hb,hp⟩,hl,hd⟩

lemma control_up {w n H z : ℕ} (hw : w ≤ n) (h : ¬ BetweenPrime w n z)
    (hz : Controlled w H z) : Controlled n H z := by
  constructor
  · rintro ⟨p,hp,hq,hd,hs⟩
    exact hz.1 ⟨p,hw.trans_lt hp,hq,hd,hs⟩
  apply le_trans _ (hz.2.trans (Nat.pow_le_pow_left hw _))
  apply prod_bound (fun _ hp => Nat.prime_of_mem_primesLE hp)
  intro p hp
  obtain ⟨hq,hd⟩ := mem_filter.mp hp
  refine ⟨Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primesLE hq⟩,hd⟩
  exact le_of_not_gt fun hh => h ⟨p,hq,hh,hd⟩

lemma cube_up {w n z d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (hz : 0 < z)
    (h : ¬ BetweenPrime w n z) (hc : PrivateCube w z) : PrivateCube n (d*z) := by
  obtain ⟨c,a,p,he,hs,hl,hp,hc,ha⟩ := hc
  have hg := no_between h hp hl (by rw [he]; exact dvd_mul_of_dvd_left hc _)
  have hm : Mark n (d*(d*z)) p :=
    ⟨hg,hp,c,d*a,by rw [he]; ring,hs,hc,dvd_mul_of_dvd_right ha _⟩
  obtain ⟨b,r,_,hr,he',hb⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos hd hz)
  have hy : d*z = b*r^2 := he'.symm.trans (mul_comm _ _)
  obtain ⟨h1,h2⟩ := hm.scale hd hdn hr (congrArg (d*·) hy) hb
  exact ⟨b,r,p,hy,hb,hg,hp,h1,h2⟩

lemma witness_up {w n z d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (h : ¬ BetweenPrime w n z) (hw : Witness w z) : Witness n (d*z) := by
  obtain ⟨p,hl,hp,hz,hs⟩ := hw
  have hg := no_between h hp hl hz
  have hc := (hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ d from fun hh =>
    (not_le_of_gt hg) ((Nat.le_of_dvd hd hh).trans hdn))).pow_left 2
  exact ⟨p,hg,hp,dvd_mul_of_dvd_right hz _,fun h => hs (hc.dvd_of_dvd_mul_left h)⟩

lemma hits_up {n d : ℕ} (m : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    (hits (m/d) (width m n d)).card ≤ (hits m n).card + n.primesLE.card := by
  classical
  let b := m/d
  let w := width m n d
  let W := hits b w
  let B := betweenRows b w n
  have hh : (W \ B).card ≤ (hits m n).card := by
    apply card_le_card_of_injOn (d*·)
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
      obtain ⟨hw,hz'⟩ := mem_filter.mp h1
      have hb : ¬ BetweenPrime w n z := fun h => h2 (mem_filter.mpr ⟨hw,h⟩)
      exact mem_filter.mpr ⟨from_window hd hw,witness_up hd hdn hb hz'⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  have h1 : W ⊆ W \ B ∪ B := by
    intro x h
    by_cases hm : x ∈ B
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hm⟩)
  exact ((card_le_card h1).trans (card_union_le _ _)).trans (Nat.add_le_add hh (between_count ..))

end E137

namespace E137

open Finset

open Classical in
noncomputable def blocked (b w n H : ℕ) := excluded b w H ∪ betweenRows b w n

open Classical in
noncomputable def wins (m n H d : ℕ) :=
  (Ioc m (m+n)).filter (fun x => d ∣ x ∧ x+d ∈ Ioc m (m+n) ∧
    Twin n H (x/d) (mark n x) (mark n (x+d)))

lemma endpoint {b w n H z d : ℕ} (hw : w ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hz : z ∈ cubeRows b w) (hb : z ∉ blocked b w n H) :
    Controlled n H z ∧ Mark n (d*z) (mark n (d*z)) := by
  classical
  obtain ⟨hl,hc⟩ := mem_filter.mp hz
  have he : z ∉ excluded b w H := fun h => hb (mem_union_left _ h)
  have hn : ¬ BetweenPrime w n z := fun h => hb (mem_union_right _ (mem_filter.mpr ⟨hl,h⟩))
  exact ⟨control_up hw hn (controlled_of_mem hl he),
    mark_spec (cube_up hd hdn (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1) hn hc)⟩

lemma twin_cover {m n d H : ℕ} (hn : 64 ≤ n) (hd : 0 < d) (hdn : d ≤ n) :
    (cubePairs (m/d) (width m n d)).card ≤
    (wins m n H d).card + (losses m n d 1).card + (losses m n d (-1)).card +
      2*(blocked (m/d) (width m n d) n H).card := by
  classical
  let b := m/d
  let w := width m n d
  let B := blocked b w n H
  let C := cubePairs b w
  let E := B ∪ B.image (fun z => z-1)
  let W := wins m n H d
  let L := losses m n d 1
  let R := losses m n d (-1)
  let Q := R.image (fun x => x-d)
  have hc : (C \ E).card ≤ (W ∪ L ∪ Q).card := by
    apply card_le_card_of_injOn (d*·)
    · intro z hz
      change d*z ∈ W ∪ L ∪ Q
      obtain ⟨h0,h1⟩ := mem_sdiff.mp hz
      obtain ⟨h2,h3⟩ := mem_filter.mp h0
      have hb1 : z ∉ B := fun h => h1 (mem_union_left _ h)
      have hb2 : z+1 ∉ B := fun h =>
        h1 (mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩))
      have hw : w ≤ n := (width_bounds m n d hd hdn).1
      obtain ⟨hc1,hp⟩ := endpoint hw hd hdn h2 hb1
      obtain ⟨hc2,hq⟩ := endpoint hw hd hdn h3 hb2
      have hx := from_window hd (mem_filter.mp h2).1
      have hy := from_window hd (mem_filter.mp h3).1
      have he : d*z+d = d*(z+1) := by ring
      by_cases hr : Exceptional n (d*(z+1)) (mark n (d*(z+1))) (-1) d
      · have hq' := hq.1
        have hR : d*(z+1) ∈ R :=
          mem_filter.mpr ⟨hy,dvd_mul_right _ _,by omega,hr⟩
        exact mem_union_right _ (mem_image.mpr ⟨_,hR,by omega⟩)
      apply mem_union_left
      by_cases hl : Exceptional n (d*z) (mark n (d*z)) 1 d
      · have hp' := hp.1
        exact mem_union_right _ (mem_filter.mpr ⟨hx,dvd_mul_right _ _,by omega,hl⟩)
      apply mem_union_left
      refine mem_filter.mpr ⟨hx,dvd_mul_right _ _,he.symm ▸ hy,?_⟩
      rw [he,Nat.mul_div_cancel_left _ hd]
      have hz0 := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp h2).1).1
      exact make_twin hd hdn hz0 hp hq hc1 hc2 hl hr
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  have hs : C ⊆ C \ E ∪ E := by
    intro x h
    by_cases hm : x ∈ E
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hm⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_union_le (W ∪ L) Q
  have h3 := card_union_le W L
  have h4 : Q.card ≤ R.card := card_image_le
  have h5 : E.card ≤ B.card + B.card :=
    (card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_image_le)
  change C.card ≤ W.card + L.card + R.card + 2*B.card
  omega

lemma restricted_count {m n d A : ℕ} (hA : 128*(4^16)*2 ≤ A)
    (hn : 64 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (ha : A ≤ width m n d) (hw : graphCut A ≤ width m n d)
    (hm : (width m n d)^(graphHeight A) ≤ m/d)
    (hh : 32*A*((hits m n).card+n.primesLE.card) ≤ width m n d) :
    n ≤ 2*A*((wins m n (32*A) d).card + (losses m n d 1).card +
      (losses m n d (-1)).card)*d := by
  classical
  let b := m/d
  let w := width m n d
  let B := blocked b w n (32*A)
  have hw64 : 64 ≤ w := by unfold w; omega
  have h1 := hits_up m hd hdn
  have h2 := (Nat.mul_le_mul_left (32*A) h1).trans hh
  have h3 : 32*A*n.primesLE.card ≤ w := (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans hh
  have h4 : 2*A*(hits b w).card ≤ w := by
    rw [mul_assoc] at h2 ⊢
    unfold b w
    omega
  have h5 := (majority_pairs hA ha hw hm h4).2
  have h6 := cost_high b (32*A) hw64
  have hl : B.card ≤ (highPart b w (32*A)).card + (hits b w).card + n.primesLE.card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (between_count ..))
  have hb : 32*A*B.card ≤ 4*w := by
    have hu := Nat.mul_le_mul_left (32*A) hl
    rw [mul_add,mul_add] at hu
    change 32*A*(hits b w).card ≤ w at h2
    omega
  have hc := Nat.mul_le_mul_left A (twin_cover (m := m) (H := 32*A) hn hd hdn)
  change A*(cubePairs b w).card ≤ A*(_ + 2*B.card) at hc
  change 2*w ≤ A*(cubePairs b w).card at h5
  rw [mul_add,mul_left_comm A 2] at hc
  rw [mul_assoc] at hb
  apply (width_mass m hd hdn).trans
  apply Nat.mul_le_mul_right
  rw [mul_assoc]
  change 2*w ≤ _
  omega

end E137

namespace E137

open Finset

def twinFactor (A M : ℕ) := 256*A*M
def twinLimit (A M : ℕ) := 64 + M + 2*M*(A+graphCut A) + twinFactor A M * 4^(twinFactor A M)
def twinHeight (A : ℕ) := graphHeight A + 33

lemma width_control {n m d A M : ℕ} (hA : 128*(4^16)*2 ≤ A)
    (hd : 0 < d) (hdM : d ≤ M) (hn : twinLimit A M ≤ n)
    (hm : n^(twinHeight A) ≤ m) (hh : twinFactor A M * (hits m n).card ≤ n) :
    n ≤ 2*A*((wins m n (32*A) d).card + (losses m n d 1).card +
      (losses m n d (-1)).card)*d := by
  let R := twinFactor A M
  have hn1 : 64+M+2*M*(A+graphCut A) ≤ n := (Nat.le_add_right _ _).trans hn
  have hn2 : R*4^R ≤ n := (Nat.le_add_left _ _).trans hn
  have hn0 : 0 < n := by omega
  have hdn : d ≤ n := by omega
  have hdm : 0 < M := by omega
  have hw := width_mass m hd hdn
  have hu : n ≤ 2*width m n d*M := hw.trans (Nat.mul_le_mul_left _ hdM)
  have he : A + graphCut A ≤ width m n d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*M by positivity)
    apply le_trans (show 2*M*(A+graphCut A) ≤ n by omega)
    exact hu.trans_eq (by ring)
  apply restricted_count hA (by omega) hd hdn (by omega) (by omega)
  · apply (Nat.le_div_iff_mul_le hd).mpr
    calc
      _ ≤ n^(graphHeight A)*n :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (width_bounds m n d hd hdn).1 _) hdn
      _ = n^(graphHeight A+1) := (pow_succ _ _).symm
      _ ≤ _ := (Nat.pow_le_pow_right hn0 (show graphHeight A+1 ≤ twinHeight A by
        unfold twinHeight; omega)).trans hm
  · have hp := (primes_few (le_refl (4^R)) n).trans (Nat.add_le_add_right hn2 n)
    have hsum : R*((hits m n).card+n.primesLE.card) ≤ 3*n := by
      rw [mul_add]
      change R*(hits m n).card ≤ n at hh
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*M by positivity)
    calc
      _ = R*((hits m n).card+n.primesLE.card) := by unfold R twinFactor; ring
      _ ≤ 3*n := hsum
      _ ≤ 4*(2*width m n d*M) := by omega
      _ = _ := by ring

noncomputable def gain (m n H d : ℕ) :=
  ((wins m n H d).card:ℝ) + ((losses m n d 1).card:ℝ) + ((losses m n d (-1)).card:ℝ)

lemma total_gain {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {A n m : ℕ}
    (hA : 128*(4^16)*2 ≤ A)
    (hn : twinLimit A (∏ p ∈ P, p) ≤ n)
    (hm : n^(twinHeight A) ≤ m)
    (hh : twinFactor A (∏ p ∈ P, p) * (hits m n).card ≤ n) :
    (n:ℝ)*factorMass P 1 ≤ 2*(A:ℝ)*(∑ d ∈ factorsOf P, gain m n (32*A) d) := by
  rw [factorMass_one P hP,mul_sum,mul_sum]
  apply sum_le_sum
  intro d hd
  have h0 := factor_pos hP hd
  have hw := width_control hA h0 (factor_bound hP hd) hn hm hh
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by exact_mod_cast h0 : (0:ℝ) < d)).mpr
  unfold gain
  exact_mod_cast hw

lemma total_wins {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {K A n m : ℕ}
    (hA : 128*(4^16)*2 ≤ A)
    (hR : ((2*A*(K+8):ℕ):ℝ)*factorMass P (3/4) < factorMass P 1)
    (hn : twinLimit A (∏ p ∈ P, p) ≤ n)
    (hm : n^(twinHeight A) ≤ m)
    (hh : twinFactor A (∏ p ∈ P, p) * (hits m n).card ≤ n) :
    K*n < ∑ d ∈ factorsOf P, (wins m n (32*A) d).card := by
  have hn1 : 64+(∏ p ∈ P, p)+2*(∏ p ∈ P, p)*(A+graphCut A) ≤ n :=
    (Nat.le_add_right _ _).trans hn
  have hn64 : 64 ≤ n := by omega
  have hpn : (∏ p ∈ P, p) ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hm' : n^32 ≤ m := (Nat.pow_le_pow_right hn0
    (show 32 ≤ twinHeight A by unfold twinHeight; omega)).trans hm
  have h1 := total_gain hP hA hn hm hh
  unfold gain at h1
  rw [sum_add_distrib,sum_add_distrib] at h1
  have h2 := loss_total hP hn64 hm' hpn (by norm_num : (1:ℝ)^2=1)
  have h3 := loss_total hP hn64 hm' hpn (by norm_num : (-1:ℝ)^2=1)
  by_contra hb
  have hw : (∑ d ∈ factorsOf P, ((wins m n (32*A) d).card:ℝ)) ≤ (K:ℝ)*n := by
    exact_mod_cast le_of_not_gt hb
  have hg := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hw h2) h3)
    (show 0 ≤ 2*(A:ℝ) by positivity)
  have hf := mul_lt_mul_of_pos_left hR (show (0:ℝ) < n by positivity)
  push_cast at hf
  have he := mul_le_mul_of_nonneg_left (mass_pos P)
    (show 0 ≤ 2*(A:ℝ)*K*n by positivity)
  linarith only [h1,hg,hf,he]

end E137

namespace E137

open Finset Filter

lemma count_wins (m n H : ℕ) (D : Finset ℕ) :
    (∑ d ∈ D, (wins m n H d).card) =
      ∑ x ∈ Ioc m (m+n), (D.filter (fun d => x ∈ wins m n H d)).card := by
  classical
  have he (d : ℕ) : (wins m n H d).card =
      ∑ x ∈ Ioc m (m+n), if x ∈ wins m n H d then 1 else 0 := by
    rw [sum_boole]
    have hh : (Ioc m (m+n)).filter (fun x => x ∈ wins m n H d) = wins m n H d := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
    rw [hh,Nat.cast_id]
  simp_rw [he]
  rw [sum_comm]
  simp only [sum_boole,Nat.cast_id]

end E137

namespace E137

open Pell Pell.Solution₁ Finset

lemma pell_lower {D : ℕ} {a : Solution₁ (D:ℤ)} (ha : IsFundamental a) (k : ℕ) :
    a.x^k ≤ (a^k).x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy : 0 ≤ (a^k).y := by
      cases k with
      | zero => simp
      | succ k => exact (y_pow_succ_pos ha.x_pos ha.2.1 k).le
    rw [pow_succ,pow_succ,x_mul]
    exact (mul_le_mul_of_nonneg_right ih ha.x_pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg hy ha.2.1.le)))

lemma pell_cancel {D : ℕ} (a : Solution₁ (D:ℤ)) {h k B : ℕ}
    (hy : (a^k).y = 2*(h:ℤ)) (hd : D ∣ B*h) :
    (D:ℤ) ∣ ((B*k:ℕ):ℤ)*a.y := by
  have hc : IsCoprime (D:ℤ) a.x := by
    refine ⟨-a.y^2,a.x,?_⟩
    rw [← a.prop]
    ring
  have hh : (D:ℤ) ∣ B*((a^k).y*a.x) := by
    rw [hy,show (B:ℤ)*(2*h*a.x) = ((B*h:ℕ):ℤ)*(2*a.x) by push_cast; ring]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
  apply (show IsCoprime (D:ℤ) (a.x^k) from hc.pow_right).dvd_of_dvd_mul_left
  rw [show a.x^k*(((B*k:ℕ):ℤ)*a.y) = B*((k:ℤ)*a.x^k*a.y) by push_cast; ring]
  exact ((pell_mod a (dvd_refl (D:ℤ)) k).2.mul_left (B:ℤ)).dvd_iff.mp hh

/-- At small index the index itself can be absorbed in the error factor.
At large index the entire radicand is small. -/
theorem almost_ramified {D J z n H B k h : ℕ} {a : Solution₁ (D:ℤ)}
    (hn : 2*J+2 ≤ n) (hz : n^((4*H+1)*J) ≤ z)
    (hB : 0 < B) (hbn : B ≤ n^(2*H)) (hd : D ∣ B*h)
    (hD : 0 < D) (ha : IsFundamental a) (hk : 0 < k)
    (hx : (a^k).x = 2*(z:ℤ)+1) (hy : (a^k).y = 2*(h:ℤ)) :
    ∃ r : ℕ, 0 < r ∧ r^J ≤ z ∧ (D:ℤ) ∣ (r:ℤ)*a.y := by
  by_cases hkn : k ≤ n
  · refine ⟨B*k,by positivity,?_,pell_cancel a hy hd⟩
    apply le_trans _ hz
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    apply le_trans (Nat.mul_le_mul hbn hkn)
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨D,hD,?_,dvd_mul_right _ _⟩
  have hy1 : 1 ≤ a.y := ha.2.1
  have ha2 : 4 ≤ a.x^2 := by nlinarith [ha.1]
  have hD1 : (D:ℤ) ≤ a.x^2 := by
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ a.y^2 by nlinarith)
      (show (0:ℤ) ≤ D by positivity)
    linarith only [hh,a.prop]
  have ht : (D:ℤ)^J*4 ≤ 2*(z:ℤ)+1 := by
    rw [← hx]
    calc
      _ ≤ (a.x^2)^J*a.x^2 := mul_le_mul (pow_le_pow_left₀ (by positivity) hD1 J) ha2
        (by decide) (by positivity)
      _ = a.x^(2*J+2) := by rw [pow_add,pow_mul]
      _ ≤ a.x^k := pow_le_pow_right₀ ha.1.le (by omega)
      _ ≤ _ := pell_lower ha k
  exact_mod_cast (show (D:ℤ)^J ≤ z by omega)

end E137

namespace E137

open Finset Filter

lemma sharpen {J H n z D : ℕ} (hn : 2 ≤ n) (hz : n^((4*H+1)*J) ≤ z)
    (hD : D^3 ≤ n^(4*H)*(z*(z+1))) : D^(3*J) ≤ z^(2*J+1) := by
  have hn0 : 0 < n := by omega
  have hz0 : 0 < z := (show 0 < n^((4*H+1)*J) by positivity).trans_le hz
  have h1 : z+1 ≤ n*z := by nlinarith
  have h2 : D^3 ≤ z^2*n^(4*H+1) := hD.trans <| calc
    _ ≤ n^(4*H)*(z*(n*z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = _ := by rw [pow_succ]; ring
  rw [pow_mul D,pow_succ z,pow_mul z]
  have h3 := Nat.pow_le_pow_left h2 J
  rw [mul_pow,← pow_mul n] at h3
  exact h3.trans (Nat.mul_le_mul_left _ hz)

lemma incidence_aux {A : ℕ} (hA : 128*(4^16)*2 ≤ A) :
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1.H1 := by
  classical
  intro K J _hJ
  let H := 32*A
  let E := (4*H+1)*J
  obtain ⟨P,hP,hR⟩ := many_factors (2*A*(K+1+8))
  let M := ∏ p ∈ P, p
  refine ⟨M,E+1+twinHeight A,twinFactor A M,?_⟩
  refine eventually_atTop.mpr ⟨2*J+2+M+twinLimit A M,?_⟩
  intro n hn m hm
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hMn : M ≤ n := by omega
  by_cases hk : n ≤ twinFactor A M * (hits m n).card
  · obtain ⟨Q,hc,hq⟩ := many_hits (le_refl (hits m n).card)
    exact Or.inl ⟨Q,by rwa [hc],hq⟩
  have he := (Nat.pow_le_pow_right hn0 (Nat.le_add_right (E+1) (twinHeight A))).trans hm
  have ht := (Nat.pow_le_pow_right hn0 (Nat.le_add_left (twinHeight A) (E+1))).trans hm
  have hhit := le_of_not_ge hk
  have hg := total_wins (K := K+1) hP hA hR (by omega : twinLimit A M ≤ n) ht hhit
  rw [count_wins] at hg
  refine Or.inr ⟨(Nat.le_self_pow (by omega : E+1 ≠ 0) n).trans he,
    fun x => (factorsOf P).filter (fun d => x ∈ wins m n H d),hg,?_⟩
  intro x hx
  constructor
  · intro d hd
    have hu := (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨factor_pos hP hu,factor_bound hP hu⟩
  refine ⟨mark n x,?_⟩
  intro d hd
  obtain ⟨hF,hW⟩ := mem_filter.mp hd
  have hdn := (factor_bound hP hF).trans hMn
  have hz : n^E ≤ x/d := by
    apply (Nat.le_div_iff_mul_le (factor_pos hP hF)).mpr
    apply (Nat.mul_le_mul_left _ hdn).trans
    rw [← pow_succ]
    exact he.trans (mem_Ioc.mp hx).1.le
  obtain ⟨_,hdiv,hx',hp,hq,hp',hq',hne,hp3,hq3,D,t,hs,hprod,hsize,
    ⟨B,hB,hbn,hBt⟩,hD,f,hf,hpq,i,hi,hfx,hfy⟩ := mem_filter.mp hW
  have hr := almost_ramified (by omega : 2*J+2 ≤ n) hz hB hbn hBt
    (Nat.pos_of_ne_zero hs.ne_zero) hf hi hfx hfy
  exact ⟨hdiv,(mem_Ioc.mp hx').2,hp,hp',hp3,mark n (x+d),D,t,hq,hq',hne,hq3,
    hs,hprod,sharpen hn2 hz hsize,hD,f,hf,hpq,hr,i,hi,hfx,hfy⟩

theorem incidence :
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1.H1 :=
  incidence_aux (A := 128*(4^16)*2) le_rfl

end E137

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1.H1 := E137.incidence
