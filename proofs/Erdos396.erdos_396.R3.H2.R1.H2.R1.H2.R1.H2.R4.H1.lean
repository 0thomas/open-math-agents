import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R4
-- Credit: @ryanchard

open Finset

namespace OMA.Erdos396R4H1Aux

lemma vsub (p X j : ℕ) [hp : Fact p.Prime] (hj : 0 < j) (hjX : j < X)
    (hdv : p ^ (padicValNat p j + 1) ∣ X) : padicValNat p (X - j) = padicValNat p j := by
  have hXj : X - j ≠ 0 := by omega
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have h1 : p ^ (padicValNat p j + 1) ∣ X - j :=
      (padicValNat_dvd_iff_le hXj).mpr (by omega)
    have h2 : p ^ (padicValNat p j + 1) ∣ X - (X - j) := Nat.dvd_sub hdv h1
    have h3 : X - (X - j) = j := by omega
    rw [h3] at h2
    have := (padicValNat_dvd_iff_le (p := p) (by omega : j ≠ 0)).mp h2
    omega
  · apply (padicValNat_dvd_iff_le hXj).mp
    apply Nat.dvd_sub
    · exact (pow_dvd_pow p (Nat.le_succ _)).trans hdv
    · exact pow_padicValNat_dvd

lemma sumfact (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∑ i ∈ range (k + 1), padicValNat p (i + 1) = padicValNat p (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ (k + 1),
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    ring

end OMA.Erdos396R4H1Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4.H1 := by
  intro k B hB hkB
  set P := ∏ q ∈ (range (B + 1)).filter Nat.Prime, q with hP
  have hPpos : 0 < P := Finset.prod_pos (fun q hq => (mem_filter.mp hq).2.pos)
  have h2P : 2 ∣ P := Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩)
  have hP2 : 2 ≤ P := Nat.le_of_dvd hPpos h2P
  have hF : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial _
  have hMgt : k + 1 < (k + 1).factorial * P := by nlinarith
  refine ⟨hMgt, ?_, ?_⟩
  · intro p hp hpM
    rcases (Nat.Prime.dvd_mul hp).mp hpM with h | h
    · have := (Nat.Prime.dvd_factorial hp).mp h
      omega
    · rcases (Prime.dvd_finset_prod_iff hp.prime _).mp h with ⟨q, hq, hpq⟩
      have hq' := mem_filter.mp hq
      have := (Nat.prime_dvd_prime_iff_eq hp hq'.2).mp hpq
      have := mem_range.mp hq'.1
      omega
  · intro t
    have hM1 : (k + 1).factorial * P ≤ (k + 1).factorial * P * (t + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨by omega, ?_⟩
    intro p hp hpB
    haveI : Fact p.Prime := ⟨hp⟩
    have hpP : p ∣ P := Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
    have hdvM : p ^ (padicValNat p (k + 1).factorial + 1) ∣ (k + 1).factorial * P := by
      rw [pow_succ]
      exact mul_dvd_mul pow_padicValNat_dvd hpP
    have hdvX : p ^ (padicValNat p (k + 1).factorial + 1) ∣ (k + 1).factorial * P * (t + 1) :=
      hdvM.trans (dvd_mul_right _ _)
    have hn1 : (k + 1).factorial * P * (t + 1) - 1 + 1 = (k + 1).factorial * P * (t + 1) := by
      omega
    refine ⟨by rw [hn1]; exact hdvX, ?_⟩
    have heq : ∀ i ∈ range (k + 1),
        padicValNat p ((k + 1).factorial * P * (t + 1) - 1 - i) = padicValNat p (i + 1) := by
      intro i hi
      have hi' := mem_range.mp hi
      have hsub : (k + 1).factorial * P * (t + 1) - 1 - i
          = (k + 1).factorial * P * (t + 1) - (i + 1) := by omega
      rw [hsub]
      apply OMA.Erdos396R4H1Aux.vsub p _ _ (by omega) (by omega)
      refine (pow_dvd_pow p ?_).trans hdvX
      have hle : padicValNat p (i + 1) ≤ padicValNat p (k + 1).factorial := by
        rw [← OMA.Erdos396R4H1Aux.sumfact p k]
        exact Finset.single_le_sum (f := fun i => padicValNat p (i + 1))
          (fun _ _ => Nat.zero_le _) hi
      omega
    rw [Finset.sum_congr rfl heq, OMA.Erdos396R4H1Aux.sumfact p k]
    omega
