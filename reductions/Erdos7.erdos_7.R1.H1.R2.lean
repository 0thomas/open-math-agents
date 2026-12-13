import OMAReductions.R_Erdos7_erdos_7_R1

/-!
Translate a distinguished hole to zero. A block of residues can be served by
any divisor for which its remainders form a singleton avoiding zero.
Hall's inequalities let us search for blocks without committing to a modulus
for each one. Unused divisors can safely be assigned the residue one.
-/

namespace OMA.R_Erdos7_erdos_7_R1_H1_R2

/-- A finite block design with sufficiently few omitted points.
Blocks may overlap. Only their collective supply of divisors matters. -/
def H1 : Prop :=
  ∃ (M p k : ℕ) (B : Fin k → Finset ℕ),
    p.Prime ∧ 3 ≤ p ∧ Odd M ∧ p.Coprime M ∧
    (p - 2) * (Finset.range M \ Finset.univ.biUnion B).card <
      (M.divisors.erase 1).card ∧
    ∀ s : Finset (Fin k), s.card ≤ (s.biUnion fun i => ((M.divisors.erase 1).filter fun d =>
      ∃ a : Fin d, a.val ≠ 0 ∧ ∀ x ∈ B i, x % d = a.val)).card

/-- The finite marriage theorem for lists of natural numbers. -/
def H2 : Prop :=
  ∀ (k : ℕ) (t : Fin k → Finset ℕ),
    (∀ s : Finset (Fin k), s.card ≤ (s.biUnion t).card) →
    ∃ f : Fin k → ℕ, Function.Injective f ∧ ∀ i, f i ∈ t i

lemma marriage : H2 := by
  intro k t
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp

theorem main : H1 → H2 → OMA.R_Erdos7_erdos_7_R1.H1 := by
  classical
  rintro ⟨M, p, k, B, hp, hp3, ho, hc, budget, hall⟩ matchBlocks
  obtain ⟨f, hf, hmem⟩ := matchBlocks k (fun i => ((M.divisors.erase 1).filter fun d =>
      ∃ a : Fin d, a.val ≠ 0 ∧ ∀ x ∈ B i, x % d = a.val)) hall
  have good (i : Fin k) := Finset.mem_filter.mp (hmem i)
  choose a ha hb using fun i => (good i).2
  let r : ℕ → ℕ := fun d =>
    if h : ∃ i, f i = d then (a h.choose).val else 1
  have assigned (i : Fin k) : r (f i) = (a i).val := by
    have h : ∃ j, f j = f i := ⟨i, rfl⟩
    unfold r
    rw [dif_pos h]
    exact congrArg (fun j => (a j).val) (hf h.choose_spec)
  let E := Finset.range M \ Finset.univ.biUnion B
  let e := E.equivFin.symm
  refine ⟨M, p, E.card, fun i => (e i).val, fun d => (r d : ℤ),
    hp, hp3, ho, hc, budget, ⟨0, ?_⟩, ?_⟩
  · intro d hd hdiv
    simp only [zero_sub, dvd_neg] at hdiv
    have hn : d ∣ r d := by exact_mod_cast hdiv
    by_cases h : ∃ i, f i = d
    · obtain ⟨i, rfl⟩ := h
      rw [assigned] at hn
      exact (a i).isLt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (ha i)) hn)
    · simp only [r, dif_neg h] at hn
      exact (Finset.mem_erase.mp hd).1 (Nat.dvd_one.mp hn)
  · intro z
    let x := (z % (M : ℤ)).toNat
    have hm : (0 : ℤ) < M := by exact_mod_cast ho.pos
    have hx : (x : ℤ) = z % (M : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
    have hlt : x < M := by
      exact_mod_cast (show (x : ℤ) < M by rw [hx]; exact Int.emod_lt_of_pos _ hm)
    have hz : (M : ℤ) ∣ z - (x : ℤ) := by
      refine ⟨z / M, ?_⟩
      rw [hx]
      have := Int.emod_add_mul_ediv z (M : ℤ)
      omega
    by_cases h : x ∈ Finset.univ.biUnion B
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      have hd := (good i).1
      have hdM := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
      have hzx : (f i : ℤ) ∣ z - (x : ℤ) := dvd_trans (by exact_mod_cast hdM) hz
      left
      refine ⟨f i, hd, ?_⟩
      change (f i : ℤ) ∣ z - (r (f i) : ℤ)
      rw [assigned, ← hb i x hi]
      have heq : (x : ℤ) = (↑(x % f i) : ℤ) + (f i : ℤ) * ↑(x / f i) := by
        exact_mod_cast (Nat.mod_add_div x (f i)).symm
      obtain ⟨b, hb'⟩ := hzx
      refine ⟨b + ↑(x / f i), ?_⟩
      rw [mul_add]
      omega
    · have hxE : x ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt, h⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hxE⟩
      right
      exact ⟨i, (show (M : ℤ) ∣ z - ((e i).val : ℤ) by rw [hi]; exact hz)⟩

end OMA.R_Erdos7_erdos_7_R1_H1_R2
