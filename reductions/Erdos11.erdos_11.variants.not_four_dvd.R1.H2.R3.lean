import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1

/-!
# Counting prime squares at the admissible exponents

Put `L = Nat.log 2 n`. There are exactly `L` exponents in `[0,L]` other than 1.
If every candidate fails, choose one obstructing prime at each exponent. All
these primes are odd. Count one occurrence of each chosen prime separately
from its subsequent occurrences.

* H1, proved below, bounds the number of occurrences of a fixed prime using
  the order of 2 modulo its square.
* H2 bounds the total allowance for subsequent occurrences. This estimate
  concerns only multiplicative orders and is independent of the integer n.
* H3 bounds the size of a matching between exponents and distinct primes
  satisfying the square congruences. It need only count one exponent per prime.

The fractions 2/5 and 3/5 are proposed sufficient bounds. The two estimates
are open here and are not claimed to follow from the representation conjecture.
-/

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3

/-- All hits of one odd prime square lie in a single residue class of exponents. -/
def H1 : Prop :=
  ∀ (n p L : ℕ) (s : Finset ℕ), p.Prime → p ≠ 2 →
    (∀ i ∈ s, i ≤ L ∧ 2 ^ i ≡ n [MOD p ^ 2]) →
    s.card ≤ L / orderOf (2 : ZMod (p ^ 2)) + 1

/-- A uniform bound for the contribution of the periods, with integer division. -/
def H2 : Prop :=
  ∀ (L : ℕ) (P : Finset ℕ), 0 < L → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    5 * (∑ p ∈ P, L / orderOf (2 : ZMod (p ^ 2))) < 2 * L

/-- A bound on simultaneous congruences with distinct exponents and distinct primes. -/
def H3 : Prop :=
  ∀ (n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ), n % 4 = 2 →
    Set.InjOn f s →
    (∀ i ∈ s, i ≤ Nat.log 2 n ∧ i ≠ 1 ∧ (f i).Prime ∧ f i ≠ 2 ∧
      2 ^ i ≡ n [MOD (f i) ^ 2]) →
    5 * s.card ≤ 3 * Nat.log 2 n

/-- Division by the period is injective on the set of hits. -/
theorem period_bound : H1 := by
  intro n p L s hp hodd hs
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hc : Nat.Coprime 2 (p ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hodd.symm).pow_right 2
  have hu : IsUnit (2 : ZMod (p ^ 2)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr hc
  let d := orderOf (2 : ZMod (p ^ 2))
  change s.card ≤ L / d + 1
  rw [← Finset.card_range (L / d + 1)]
  apply Finset.card_le_card_of_injOn (fun i => i / d)
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs i hi).1))
  · intro i hi j hj heq
    apply Nat.ext_div_modEq (n := d) heq
    apply hu.isOfFinOrder.pow_eq_pow_iff_modEq.mp
    have h := (hs i hi).2.trans (hs j hj).2.symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1.H2 := by
  intro h1 h2 h3 n hn
  let L := Nat.log 2 n
  have hL : 0 < L := Nat.le_log_of_pow_le (by decide) (by simp; omega)
  let I := (Finset.range (L + 1)).erase 1
  have hcard : I.card = L := by
    have hmem : 1 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    simp [I, Finset.card_erase_of_mem hmem]
  have window : ∀ i ∈ I, i ≤ L ∧ i ≠ 1 := by
    intro i hi
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hi
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hr), hne⟩
  by_contra hfail
  have bad : ∀ i ∈ I, ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ^ i ≡ n [MOD p ^ 2] := by
    intro i hi
    obtain ⟨hiL, hi1⟩ := window i hi
    have hle : 2 ^ i ≤ n := Nat.pow_le_of_le_log (by omega) hiL
    have hns : ¬ Squarefree (n - 2 ^ i) := fun hs =>
      hfail ⟨n - 2 ^ i, i, hs, (Nat.sub_add_cancel hle).symm⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hd⟩ := hns
    have hmod : 2 ^ i ≡ n [MOD p ^ 2] :=
      (Nat.modEq_iff_dvd' hle).mpr (by simpa [pow_two] using hd)
    refine ⟨p, hp, ?_, hmod⟩
    rintro rfl
    change 2 ^ i % 4 = n % 4 at hmod
    by_cases hi0 : i = 0
    · simp [hi0, hn] at hmod
    · have hd4 : 4 ∣ 2 ^ i := pow_dvd_pow 2 (show 2 ≤ i by omega)
      rw [Nat.mod_eq_zero_of_dvd hd4, hn] at hmod
      contradiction
  choose! f hf using bad
  let P := I.image f
  have primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hf i hi).1, (hf i hi).2.1⟩
  -- Take one representative exponent for each chosen prime.
  have hP : 5 * P.card ≤ 3 * L := by
    have hsurj : Set.SurjOn f (↑I : Set ℕ) P := by
      intro p hp
      exact Finset.mem_image.mp hp
    obtain ⟨s, hs, hinj, him⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
    rw [← him, Finset.card_image_of_injOn hinj]
    apply h3 n s f hn hinj
    intro i hi
    exact ⟨(window i (hs hi)).1, (window i (hs hi)).2, hf i (hs hi)⟩
  -- Sum the per-prime bounds over the fibers of the chosen assignment.
  have htotal : L ≤ (∑ p ∈ P, L / orderOf (2 : ZMod (p ^ 2))) + P.card := by
    calc
      L = I.card := hcard.symm
      _ = ∑ p ∈ P, (I.filter fun i => f i = p).card := Finset.card_eq_sum_card_image f I
      _ ≤ ∑ p ∈ P, (L / orderOf (2 : ZMod (p ^ 2)) + 1) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        apply h1 n p L _ (primes p hp).1 (primes p hp).2
        intro i hi
        obtain ⟨hiI, rfl⟩ := Finset.mem_filter.mp hi
        exact ⟨(window i hiI).1, (hf i hiI).2.2⟩
      _ = _ := by simp [Finset.sum_add_distrib]
  have hperiods := h2 L P hL primes
  omega

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3
