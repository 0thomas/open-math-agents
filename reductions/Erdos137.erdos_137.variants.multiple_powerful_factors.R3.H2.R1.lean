import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1

open Finset Filter
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3 (unique_multiple square_in_block)

/-- Elementary averaging problem. Each p ≤ n occurs at most floor(n/p)+1
times in the whole block. The product of the floor(n/p) contributions
divides n!, and the extra copies cost at most n^π(n). -/
def H1 : Prop := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
  ∃ A : Finset ℕ, A.card = k ∧ ∀ i ∈ A, 12*i+12 ≤ n ∧
    (∏ x ∈ Ioc (m+12*i) ((m+12*i)+12), ∏ p ∈ ((x.primeFactors.filter (fun p => ¬ p^2 ∣ x))).filter (· ≤ n), p) ≤ n^26

/-- Fixed-degree Diophantine estimate. An abc-type radical lower bound
for the product of twelve consecutive integers with exponent 11-ε
would suffice, since rad(x)^2 divides x times its simple part. -/
def H2 : Prop := ∀ᶠ a : ℕ in atTop, (a+12)^9 ≤ (∏ x ∈ Ioc a (a+12), ∏ p ∈ (x.primeFactors.filter (fun p => ¬ p^2 ∣ x)), p)

lemma large_factor (a n : ℕ)
    (h : (∏ x ∈ Ioc a (a+12), ∏ p ∈ ((x.primeFactors.filter (fun p => ¬ p^2 ∣ x))).filter (· ≤ n), p) < (∏ x ∈ Ioc a (a+12), ∏ p ∈ (x.primeFactors.filter (fun p => ¬ p^2 ∣ x)), p)) :
    ∃ p : ℕ, n < p ∧ ∃ x ∈ Ioc a (a+12), p ∈ (x.primeFactors.filter (fun p => ¬ p^2 ∣ x)) := by
  by_contra! hb
  apply h.ne
  apply prod_congr rfl
  intro x hx
  have he : ((x.primeFactors.filter (fun p => ¬ p^2 ∣ x))).filter (· ≤ n) = (x.primeFactors.filter (fun p => ¬ p^2 ∣ x)) := by
    apply filter_true_of_mem
    intro p hp
    exact le_of_not_gt fun hgt => hb p hgt x hx hp
  rw [he]

lemma scale {n a : ℕ} (hn : 512 < n) (ha : n^3 < a+n) :
    n^26 < (a+12)^9 := by
  have hsq : 2 ≤ n^2 := by nlinarith
  have hd : n^3 ≤ 2*(a+12) := by
    have : 2*n ≤ n^3 := by rw [pow_succ]; exact Nat.mul_le_mul_right n hsq
    omega
  have h := Nat.pow_le_pow_left hd 9
  rw [mul_pow, ← pow_mul] at h
  apply Nat.lt_of_mul_lt_mul_left (a := 2^9)
  exact lt_of_lt_of_le (show 2^9*n^26 < n^(3*9) by
    rw [Nat.mul_comm, show 3*9 = 26+1 by decide, pow_succ n 26]
    exact Nat.mul_lt_mul_of_pos_left hn (by positivity)) h

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3.H2 := by
  intro hav hwin k
  obtain ⟨N,hN⟩ := eventually_atTop.mp hwin
  filter_upwards [hav k, eventually_ge_atTop N, eventually_ge_atTop 513] with n hA hn hn'
  intro m _ T ht
  have hc : n^3 < m+n := by
    have hT : 4*n ≤ T := le_max_left _ _
    have h := Nat.mul_le_mul_left n (Nat.pow_le_pow_left hT 2)
    nlinarith
  have hm : n ≤ m := by
    have : 2*n ≤ n^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right n (by nlinarith)
    omega
  obtain ⟨A,hcard,hprop⟩ := hA m
  have hex (i : ℕ) (hi : i ∈ A) :
      ∃ p : ℕ, n < p ∧ ∃ x ∈ Ioc (m+12*i) (m+12*i+12), p ∈ (x.primeFactors.filter (fun p => ¬ p^2 ∣ x)) :=
    large_factor _ _ ((hprop i hi).2.trans_lt
      ((scale hn' (show n^3 < m+12*i+n by omega)).trans_le (hN _ (by omega))))
  let f (i : ℕ) := if hi : i ∈ A then (hex i hi).choose else 0
  have hf (i : ℕ) (hi : i ∈ A) :
      n < f i ∧ ∃ x ∈ Ioc m (m+n), m+12*i < x ∧ x ≤ m+12*i+12 ∧
        (f i).Prime ∧ f i ∣ x ∧ ¬ (f i)^2 ∣ x := by
    simp only [f, dif_pos hi]
    obtain ⟨hp,x,hx,hs⟩ := (hex i hi).choose_spec
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    obtain ⟨hd,hsq⟩ := mem_filter.mp hs
    have := (hprop i hi).1
    exact ⟨hp,x,mem_Ioc.mpr (by omega),hl,hu,Nat.prime_of_mem_primeFactors hd,
      Nat.dvd_of_mem_primeFactors hd,hsq⟩
  refine ⟨A.image f, ?_, ?_⟩
  · rw [card_image_of_injOn, hcard]
    intro i hi j hj he
    obtain ⟨hp,x,hx,hl,hu,_,hd,_⟩ := hf i hi
    obtain ⟨_,y,hy,hl',hu',_,hd',_⟩ := hf j hj
    rw [← he] at hd'
    have := unique_multiple hp hx hy hd hd'
    omega
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hb,x,hx,_,_,hpr,hd,hs⟩ := hf i hi
    refine ⟨hpr, hd.trans (dvd_prod_of_mem id hx), ?_⟩
    intro hsq
    obtain ⟨b,_,hl,hu⟩ := square_in_block hpr hb hsq
    have hd' : (f i)^2 ∣ b*(f i)^2 := dvd_mul_left _ _
    have he := unique_multiple hb hx (mem_Ioc.mpr ⟨hl,hu⟩) hd
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd')
    exact hs (he.symm ▸ hd')

end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1
