import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2

open Filter Real Finset
namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1

open scoped Classical

/-- With expected count near 2, the factor-four pair sieve predicts at most
4 * 2² / 9 = 16/9 ordered within-block pairs. Allow slack on both moments. -/
def H1 : Prop := ∃ K : ℕ, 0 < K ∧ ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧
  ∀ᶠ N : ℕ in atTop, ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log N) ≤ Z)) ∧
    let small := fun p : ℕ => p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log N
    ∀ (h : Fin 9 × Fin K → ℕ), Function.Injective h → (∀ a, h a ≤ N) →
      (∀ p : ℕ, p.Prime → ∃ v : ℕ, ∀ a, ¬ Nat.ModEq p (h a) v) →
      (∀ a b, h a < h b → ∀ p : ℕ, p.Prime → p ∣ h b - h a → (p : ℝ) ≤ ε * log N) →
      ∀ b : ℕ, (∀ a p, small p → ¬ p ∣ b + h a) →
        let hits (n : ℕ) (i : Fin 9) := (univ.filter fun j : Fin K => (n + h (i,j)).Prime).card
        ∃ (D : Finset (Fin 9 × Fin K → ℕ)) (coeff : (Fin 9 × Fin K → ℕ) → ℝ),
          (∀ d ∈ D, 0 < ∏ a, d a ∧ (∏ a, d a) ^ 4 ≤ N) ∧
          let s := (Ioc N (2 * N)).filter fun n => ∀ p, small p → Nat.ModEq p n b
          let w := fun n : ℕ => (∑ d ∈ D, if ∀ a, d a ∣ n + h a then coeff d else 0) ^ 2
          0 < ∑ n ∈ s, w n ∧
          199 / 100 * (∑ n ∈ s, w n) ≤
            ∑ n ∈ s, w n * ∑ i, (hits n i : ℝ) ∧
          (∑ n ∈ s, w n * ∑ i, (hits n i : ℝ) * (hits n i - 1 : ℝ)) ≤
            17 / 9 * ∑ n ∈ s, w n

/-- Simultaneous pre-sieving in one residue class. -/
def H2 : Prop := ∀ (x : ℝ) (Z : ℕ) (r : ℕ → ℕ), ∃ b : ℕ,
  ∀ p : ℕ, p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ x → Nat.ModEq p b (r p)

lemma crt : H2 := by
  classical
  intro x Z r
  let t := (range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p ≠ Z
  have prime : ∀ p ∈ t, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2.1
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r id t
    (fun p hp => (prime p hp).ne_zero)
    (fun p hp q hq ne => (Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
  exact ⟨b, fun p hp => hb p (mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor hp.2.2)), hp.1, hp.2.1⟩)⟩

lemma single {K : ℕ} (h : Fin 9 × Fin K → ℕ) (n : ℕ)
    (no : ¬ ∃ a b : Fin 9 × Fin K, a.1 < b.1 ∧ (n + h a).Prime ∧ (n + h b).Prime) :
    let hits (n : ℕ) (i : Fin 9) := (univ.filter fun j : Fin K => (n + h (i,j)).Prime).card
    2 * (∑ i, (hits n i : ℝ)) ≤
      2 + ∑ i, (hits n i : ℝ) * (hits n i - 1 : ℝ) := by
  intro hits
  by_cases ex : ∃ i j, (n + h (i,j)).Prime
  · obtain ⟨i,j,hj⟩ := ex
    have zero (k : Fin 9) (ne : k ≠ i) : hits n k = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro l hl
      have pl := (mem_filter.mp hl).2
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact no ⟨(k,l),(i,j),lt,pl,hj⟩
      · exact no ⟨(i,j),(k,l),gt,hj,pl⟩
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ ne => by simp [zero k ne]),
        sum_eq_single_of_mem i (mem_univ _) (fun k _ ne => by simp [zero k ne])]
    rcases le_or_gt (hits n i) 1 with le | gt
    · have le' : (hits n i : ℝ) ≤ 1 := by exact_mod_cast le
      nlinarith
    · have ge : (2 : ℝ) ≤ hits n i := by exact_mod_cast gt
      nlinarith
  · push Not at ex
    simp [hits, ex]

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2.H1 := by
  classical
  rintro ⟨K,hK,ε,c,he,heu,hc,ev⟩ combine
  refine ⟨K,hK,ε,c,he,heu,hc,?_⟩
  filter_upwards [ev] with N hN
  obtain ⟨Z,hZ,sieve⟩ := hN
  refine ⟨Z,hZ,?_⟩
  intro small h inj bound adm smooth r avoid
  obtain ⟨b,hb⟩ := combine (ε * log N) Z r
  obtain ⟨D,coeff,_,est⟩ := sieve h inj bound adm smooth b (by
    intro a p hp
    exact fun d => avoid a p hp (((hb p hp).add_right (h a)).dvd_iff (dvd_refl p) |>.mp d))
  let s := (Ioc N (2 * N)).filter fun n => ∀ p, small p → Nat.ModEq p n b
  let w := fun n : ℕ => (∑ d ∈ D, if ∀ a, d a ∣ n + h a then coeff d else 0) ^ 2
  obtain ⟨mass,first,pairs⟩ := est
  let hits (n : ℕ) (i : Fin 9) := (univ.filter fun j : Fin K => (n + h (i,j)).Prime).card
  by_contra no
  have point (n : ℕ) (hn : n ∈ s) :
      2 * (w n * ∑ i, (hits n i : ℝ)) ≤
      2 * w n + w n * ∑ i, (hits n i : ℝ) * (hits n i - 1 : ℝ) := by
    obtain ⟨bounds,res⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp bounds
    have pos : 0 ≤ w n := sq_nonneg _
    have one := single h n (fun occ => no ⟨n,lo,hi,fun p hp =>
      (res p hp).trans (hb p hp),occ⟩)
    dsimp only at one
    linarith only [mul_le_mul_of_nonneg_left one pos]
  have total := sum_le_sum point
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at total
  linarith only [total, mass, first, pairs]

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1
