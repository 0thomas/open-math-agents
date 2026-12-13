import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2

open Filter Real Erdos5
open scoped Topology

private lemma rise (a b : ℕ) (c : ℕ → Fin 4) (hab : a < b) (h : c a < c b) :
    ∃ m, a ≤ m ∧ m < b ∧ c m < c (m+1) := by
  by_contra! hn
  suffices ∀ t, a ≤ t → t ≤ b → c t ≤ c a from h.not_ge (this b hab.le le_rfl)
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ t ht ih => exact fun hb => (hn t ht hb).trans (ih (by omega))

private lemma approxLimit (f : ℕ → ℝ) (u : ℝ)
    (h : ∀ k : ℕ, |f k - u| < 1 / ((k : ℝ) + 1)) : Tendsto f atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with k hk
  rw [Real.dist_eq]
  exact (h k).trans hk

-- A covered interval of primes spanning at least two ordered blocks.
def H1 : Prop := ∀ β : Fin 4 → ℝ, Monotone β → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ a b : ℕ, N ≤ a ∧ a < b ∧ ∃ x L : ℝ, 0 < L ∧ ∃ c : ℕ → Fin 4,
      c a < c b ∧ ∀ m ∈ Set.Icc a b,
        |((Nat.nth Nat.Prime m : ℝ) - x) / L - β (c m)| < ε ∧
        |log (Nat.nth Nat.Prime m) / L - 1| < ε

-- Changing from a common affine scale to the logarithm at the left prime.
def H2 : Prop := ∀ (n : ℕ → ℕ) (x L : ℕ → ℝ) (u v : ℝ),
    (∀ k, 0 < L k) →
    Tendsto (fun k => ((Nat.nth Nat.Prime (n k) : ℝ) - x k) / L k) atTop (𝓝 u) →
    Tendsto (fun k => ((Nat.nth Nat.Prime (n k + 1) : ℝ) - x k) / L k) atTop (𝓝 v) →
    Tendsto (fun k => log (Nat.nth Nat.Prime (n k)) / L k) atTop (𝓝 1) →
    Tendsto (fun k => (primeGap (n k) : ℝ) / log (Nat.nth Nat.Prime (n k)))
      atTop (𝓝 (v - u))

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1.H1 := by
  intro windows scale β hm
  have hw := fun k : ℕ => windows β hm (1 / ((k : ℝ) + 1)) (by positivity) k
  choose a b ha hab x L hL c hc hall using hw
  choose m hlo hhi hr using fun k => rise (a k) (b k) (c k) (hab k) (hc k)
  have hf : ∃ᶠ k : ℕ in atTop, ∃ i j : Fin 4, c k (m k) = i ∧ c k (m k + 1) = j :=
    (Eventually.of_forall fun k => ⟨_, _, rfl, rfl⟩).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp hf
  obtain ⟨j,hj⟩ := frequently_exists.mp hi
  obtain ⟨s,hs,he⟩ := extraction_of_frequently_atTop hj
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono (fun k => (ha k).trans (hlo k)) tendsto_id
  obtain ⟨t,ht,hmono⟩ := strictMono_subseq_of_tendsto_atTop (hmt.comp hs.tendsto_atTop)
  let r := s ∘ t
  have hrt : Tendsto r atTop atTop := (hs.comp ht).tendsto_atTop
  have left := fun k => hall k (m k) ⟨hlo k, (hhi k).le⟩
  have right := fun k => hall k (m k + 1) ⟨(hlo k).trans (Nat.le_succ _), hhi k⟩
  refine ⟨i,j,?_,m ∘ r,hmono,scale _ (x ∘ r) (L ∘ r) _ _ (fun k => hL _) ?_ ?_ ?_⟩
  · rw [← (he 0).1, ← (he 0).2]
    exact hr _
  · apply approxLimit
    intro k
    rw [← (he (t k)).1]
    exact (left (r k)).1.trans_le (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast (show k ≤ r k from (hs.comp ht).id_le k)) _))
  · apply approxLimit
    intro k
    rw [← (he (t k)).2]
    exact (right (r k)).1.trans_le (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast (show k ≤ r k from (hs.comp ht).id_le k)) _))
  · exact (approxLimit _ _ (fun k => (left k).2)).comp hrt

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2
