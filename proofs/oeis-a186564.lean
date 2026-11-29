import OMAStatements.S_oeis_a186564

/- Appending a row gives a linear transfer operator. The recurrence for fixed strips and thirteen initial values imply the original generating function. -/
namespace A186564Certificate
open OMA.S_oeis_a186564

abbrev Row := Fin 7 → Fin 3
abbrev Strip := Row × Row × Row

def pack {k : ℕ} (s : Strip) (v : Fin k → Row) : Fin (k + 3) → Row :=
  Fin.cons s.1 (Fin.cons s.2.1 (Fin.cons s.2.2 v))

def advance (s : Strip) (r : Row) : Strip := (s.2.1, s.2.2, r)

def headBlock (s : Strip) (j : ℕ) := blk (n := 1) (pack s Fin.elim0) 0 j

def compatible (s t : Strip) : Prop :=
  (∀ j : Fin 4, headBlock s j * headBlock s (j.val + 1) =
    headBlock s (j.val + 1) * headBlock s j) ∧
  (∀ j : Fin 5, headBlock s j * headBlock t j = headBlock t j * headBlock s j)

instance (s t : Strip) : Decidable (compatible s t) := by
  unfold compatible
  infer_instance

theorem shift_block {n : ℕ} (v : Fin (n+3) → Row) (i j : ℕ) :
    blk (n := n+1) v (i+1) j = blk (n := n) (Fin.tail v) i j := by
  ext r c
  simp only [blk, Matrix.of_apply, ent]
  by_cases h : i + r.val < n+2 ∧ j + c.val < 7
  · have h' : i+1+r.val < n+1+2 ∧ j + c.val < 7 := by omega
    rw [dif_pos h', dif_pos h]
    congr 3
    apply Fin.ext
    simp
    omega
  · have h' : ¬ (i+1+r.val < n+1+2 ∧ j+c.val < 7) := by omega
    rw [dif_neg h', dif_neg h]

theorem head_block {k : ℕ} (s : Strip) (v : Fin k → Row) (j : ℕ) :
    blk (n := k+1) (pack s v) 0 j = headBlock s j := by
  ext r c
  fin_cases r <;> by_cases h : j + c.val < 7 <;>
    (simp [headBlock, blk, ent, pack, h]; try rfl)

theorem tail_pack {k : ℕ} (s : Strip) (r : Row) (v : Fin k → Row) :
    Fin.tail (pack s (Fin.cons r v)) = pack (advance s r) v := by
  simp [pack, advance]

theorem good_step {k : ℕ} (s : Strip) (r : Row) (v : Fin k → Row) :
    Good (n := k+2) (pack s (Fin.cons r v)) ↔
      compatible s (advance s r) ∧ Good (n := k+1) (pack (advance s r) v) := by
  unfold Good compatible
  conv_lhs =>
    lhs
    rw [Fin.forall_fin_succ]
  conv_lhs =>
    rhs
    change ∀ i : Fin (k+1), _
    rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero, Fin.val_succ, shift_block, tail_pack, head_block]
  tauto

def ways (k : ℕ) (s : Strip) : ℤ :=
  ∑ v : Fin k → Row, if Good (n := k+1) (pack s v) then 1 else 0

theorem sum_cons {k : ℕ} (f : (Fin (k+1) → Row) → ℤ) :
    ∑ v, f v = ∑ r : Row, ∑ w : Fin k → Row, f (Fin.cons r w) := by
  calc
    _ = ∑ p : Row × (Fin k → Row), f (Fin.cons p.1 p.2) :=
      ((Fin.consEquiv (fun _ : Fin (k+1) => Row)).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

theorem ways_succ (k : ℕ) (s : Strip) :
    ways (k+1) s = ∑ r : Row, if compatible s (advance s r) then ways k (advance s r) else 0 := by
  unfold ways
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : compatible s (advance s r) <;> simp [good_step, h]

theorem total (k : ℕ) : (a (k+1) : ℤ) = ∑ s : Strip, ways k s := by
  have hc {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
      (((Finset.univ.filter p).card : ℕ) : ℤ) = ∑ x, if p x then (1 : ℤ) else 0 := by
    simp
  unfold a
  rw [hc, sum_cons]
  simp_rw [sum_cons (k := k+1), sum_cons (k := k)]
  simp only [Fintype.sum_prod_type, ways, pack]
  rfl

def transfer : (Strip → ℤ) →ₗ[ℤ] (Strip → ℤ) where
  toFun f s := ∑ r : Row, if compatible s (advance s r) then f (advance s r) else 0
  map_add' f g := by
    funext s
    change (∑ r : Row, if compatible s (advance s r) then f (advance s r) + g (advance s r) else 0) = _ + _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    split <;> simp_all
  map_smul' c f := by
    funext s
    change (∑ r : Row, if compatible s (advance s r) then c * f (advance s r) else 0) = c * _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    split <;> simp_all

theorem transfer_ways (k : ℕ) : transfer (ways k) = ways (k+1) :=
  funext fun s => (ways_succ k s).symm

def defect (k : ℕ) : Strip → ℤ :=
  ways (k+7) - (2 : ℕ) • ways (k+6) + ways (k+5) - (2 : ℕ) • ways (k+4) +
  (4 : ℕ) • ways (k+3) - (2 : ℕ) • ways (k+2) - (2 : ℕ) • ways (k+1) + (2 : ℕ) • ways k

theorem defect_step (k : ℕ) : transfer (defect k) = defect (k+1) := by
  simp only [defect, map_add, map_sub, map_nsmul, transfer_ways]

def UniformCheck : Prop := defect 6 = 0

def InitialCheck : Prop := ∀ n : ℕ, 0 < n → n < 14 →
  a n = ([0,12122,2617,4807,11557,21007,23389,27391,33445,44263,68269,104335,154693,256359] : List ℕ)[n]!

theorem recurrence (hc : UniformCheck) (n : ℕ) (hn : 14 ≤ n) :
    (a n : ℤ) = 2 * a (n-1) - a (n-2) + 2 * a (n-3) - 4 * a (n-4) +
      2 * a (n-5) + 2 * a (n-6) - 2 * a (n-7) := by
  have allZero (k : ℕ) : defect (6+k) = 0 := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      change defect ((6+k)+1) = 0
      rw [← defect_step, ih, map_zero]
  set k := n-8 with hk
  have z : defect k = 0 := by
    have e : k = 6+(n-14) := by omega
    rw [e, allZero]
  have h : ∑ s : Strip, defect k s = 0 := by simp [z]
  have scaled (m c : ℕ) : (∑ s : Strip, (c • ways m) s) = (c : ℤ) * a (m+1) := by
    change (∑ s : Strip, c • ways m s) = _
    simp only [nsmul_eq_mul, ← Finset.mul_sum, ← total]
  simp only [defect, Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, scaled, ← total] at h
  have e0 : n = k+8 := by omega
  rw [e0]
  simp +arith at h ⊢
  linarith

open PowerSeries in
theorem from_finite_checks (h₁ : UniformCheck) (h₂ : InitialCheck) : type_of% @OMA.S_oeis_a186564.main := by
  refine ⟨recurrence h₁, ?_⟩
  let F := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)
  change F * _ = _
  have den : F * ((1-X)*(1-X-2*X^3+2*X^4-2*X^6)) = F - (2 : ℕ) • (F * X^1) + (F * X^2) - (2 : ℕ) • (F * X^3) + (4 : ℕ) • (F * X^4) - (2 : ℕ) • (F * X^5) - (2 : ℕ) • (F * X^6) + (2 : ℕ) • (F * X^7) := by
    simp only [nsmul_eq_mul]
    ring
  have num : (X : PowerSeries ℚ) * (12122-21627*X+11695*X^2-19684*X^3+45954*X^4-30458*X^5-31744*X^6+15662*X^7+14520*X^8-3552*X^9-10944*X^10+16928*X^12) = (12122 : ℕ) • (X^1) - (21627 : ℕ) • (X^2) + (11695 : ℕ) • (X^3) - (19684 : ℕ) • (X^4) + (45954 : ℕ) • (X^5) - (30458 : ℕ) • (X^6) - (31744 : ℕ) • (X^7) + (15662 : ℕ) • (X^8) + (14520 : ℕ) • (X^9) - (3552 : ℕ) • (X^10) - (10944 : ℕ) • (X^11) + (16928 : ℕ) • (X^13) := by
    simp only [nsmul_eq_mul]
    ring
  rw [den, num]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  simp only [nsmul_eq_mul]
  by_cases hn : 14 ≤ n
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
    have hq : (a n : ℚ) = 2*a (n-1) - a (n-2) + 2*a (n-3) - 4*a (n-4) + 2*a (n-5) + 2*a (n-6) - 2*a (n-7) := by
      exact_mod_cast recurrence h₁ n hn
    norm_num
    linarith only [hq]
  · unfold InitialCheck at h₂
    have c1 : a 1 = 12122 := h₂ 1 (by decide) (by decide)
    have c2 : a 2 = 2617 := h₂ 2 (by decide) (by decide)
    have c3 : a 3 = 4807 := h₂ 3 (by decide) (by decide)
    have c4 : a 4 = 11557 := h₂ 4 (by decide) (by decide)
    have c5 : a 5 = 21007 := h₂ 5 (by decide) (by decide)
    have c6 : a 6 = 23389 := h₂ 6 (by decide) (by decide)
    have c7 : a 7 = 27391 := h₂ 7 (by decide) (by decide)
    have c8 : a 8 = 33445 := h₂ 8 (by decide) (by decide)
    have c9 : a 9 = 44263 := h₂ 9 (by decide) (by decide)
    have c10 : a 10 = 68269 := h₂ 10 (by decide) (by decide)
    have c11 : a 11 = 104335 := h₂ 11 (by decide) (by decide)
    have c12 : a 12 = 154693 := h₂ 12 (by decide) (by decide)
    have c13 : a 13 = 256359 := h₂ 13 (by decide) (by decide)
    generalize hseq : a = seq at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 ⊢
    interval_cases n <;> norm_num [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]

end A186564Certificate

/- A quotient with 32 classes gives the recurrence and the initial values once its class sizes and outgoing counts are established. -/
namespace A186564Certificate
open OMA.S_oeis_a186564
abbrev ClassId := Fin 32

def classSize (i : ClassId) : ℤ := (#[11537,24,36,36,12,6,12,12,6,2,6,48,4,36,36,12,108,18,6,72,4,18,2,18,12,6,6,6,12,6,2,1] : Array ℤ)[i.val]!

def transitions : Array (List (ClassId × ℤ)) := #[
  [],
  [(1,1)],
  [(3,1)],
  [(6,1)],
  [(7,1)],
  [(8,1)],
  [(10,1)],
  [(17,1)],
  [(18,1)],
  [(31,1)],
  [(0,2),(10,1)],
  [(0,2),(17,1)],
  [(0,2),(22,1)],
  [(0,2),(23,1)],
  [(0,2),(25,1)],
  [(0,2),(31,1)],
  [(0,3)],
  [(4,2),(5,1)],
  [(19,2),(21,1)],
  [(0,6),(11,1),(16,2)],
  [(0,6),(16,3)],
  [(0,6),(19,2),(23,1)],
  [(0,6),(20,2),(22,1)],
  [(0,6),(24,2),(25,1)],
  [(0,6),(26,1),(28,2)],
  [(0,6),(29,2),(31,1)],
  [(0,8),(17,1)],
  [(0,8),(31,1)],
  [(0,9)],
  [(0,24),(26,1),(28,2)],
  [(0,24),(29,2),(31,1)],
  [(0,26),(29,2),(31,1)]
]

def matrixEntry (i j : ClassId) : ℤ :=
  ((transitions[i.val]!).map fun p => if p.1 = j then p.2 else 0).sum

def totalsMap {I : Type} [Fintype I] (weights : I → ℤ) : (I → ℤ) →ₗ[ℤ] ℤ where
  toFun f := ∑ i, weights i * f i
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

def quotientStep : (ClassId → ℤ) →ₗ[ℤ] (ClassId → ℤ) where
  toFun f i := totalsMap (matrixEntry i) f
  map_add' f g := by funext i; exact map_add _ _ _
  map_smul' c f := by funext i; exact map_smul _ _ _

def liftClasses (c : Strip → Option ClassId) : (ClassId → ℤ) →ₗ[ℤ] (Strip → ℤ) where
  toFun f s := (c s).elim 0 f
  map_add' f g := by funext s; cases h : c s <;> simp [h]
  map_smul' t f := by funext s; cases h : c s <;> simp [h]

def indicator (i : ClassId) (j : ClassId) : ℤ := if i = j then 1 else 0

theorem agree_on_indicators {M : Type} [AddCommGroup M]
    (P Q : (ClassId → ℤ) →ₗ[ℤ] M) (h : ∀ i, P (indicator i) = Q (indicator i)) : P = Q := by
  apply LinearMap.ext
  intro f
  have e : (∑ i : ClassId, f i • indicator i) = f := by
    funext j
    simp [indicator, Finset.sum_apply, mul_ite]
  rw [← e, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = f i • P (indicator i) := P.map_smul (f i) (indicator i)
    _ = f i • Q (indicator i) := congrArg (f i • ·) (h i)
    _ = _ := (Q.map_smul (f i) (indicator i)).symm

def snapshots : Array (Array ℤ) := #[
  #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  #[0,1,1,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,9,9,9,9,9,9,9,9,9,9,27,27,29],
  #[0,1,1,1,1,1,3,3,3,29,3,3,9,9,9,29,0,3,27,9,9,27,27,27,27,83,3,29,0,27,83,83],
  #[0,1,1,3,3,3,3,3,27,83,3,3,27,27,83,83,0,3,45,3,0,45,45,137,3,137,3,83,0,3,137,137],
  #[0,1,3,3,3,27,3,3,45,137,3,3,45,137,137,137,0,9,51,3,0,143,45,143,3,143,3,137,0,3,143,143],
  #[0,1,3,3,3,45,3,9,51,143,3,9,45,143,143,143,0,33,149,3,0,149,45,149,3,149,9,143,0,3,149,149],
  #[0,1,3,3,9,51,3,33,149,149,3,33,45,149,149,149,0,51,155,9,0,155,45,155,9,155,33,149,0,9,155,155],
  #[0,1,3,3,33,149,3,51,155,155,3,51,45,155,155,155,0,69,173,33,0,173,45,173,33,173,51,155,0,33,173,173],
  #[0,1,3,3,51,155,3,69,173,173,3,69,45,173,173,173,0,215,239,51,0,239,45,239,51,239,69,173,0,51,239,239],
  #[0,1,3,3,69,173,3,215,239,239,3,215,45,239,239,239,0,257,341,69,0,341,45,341,69,341,215,239,0,69,341,341],
  #[0,1,3,3,215,239,3,257,341,341,3,257,45,341,341,341,0,311,479,215,0,479,45,479,215,479,257,341,0,215,479,479],
  #[0,1,3,3,257,341,3,311,479,479,3,311,45,479,479,479,0,669,909,257,0,909,45,909,257,909,311,479,0,257,909,909],
  #[0,1,3,3,311,479,3,669,909,909,3,669,45,909,909,909,0,855,1423,311,0,1423,45,1423,311,1423,669,909,0,311,1423,1423],
  #[0,1,3,3,669,909,3,855,1423,1423,3,855,45,1423,1423,1423,0,1101,2045,669,0,2045,45,2045,669,2045,855,1423,0,669,2045,2045]
]

def snapshot (k : ℕ) (i : ClassId) : ℤ := (snapshots[k]!)[i.val]!

theorem first_snapshot : snapshot 0 = fun _ => 1 := by
  funext i
  exact (by decide : ∀ j : ClassId, snapshot 0 j = 1) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
theorem snapshot_step : ∀ k : Fin 13, ∀ i : ClassId,
    quotientStep (snapshot k) i = snapshot (k.val+1) i := by decide

theorem zero_defect : snapshot 13 - (2 : ℕ) • snapshot 12 + snapshot 11 - (2 : ℕ) • snapshot 10 +
    (4 : ℕ) • snapshot 9 - (2 : ℕ) • snapshot 8 - (2 : ℕ) • snapshot 7 + (2 : ℕ) • snapshot 6 = 0 := by
  funext i
  exact (by decide : ∀ j : ClassId, snapshot 13 j - 2 * snapshot 12 j + snapshot 11 j - 2 * snapshot 10 j +
    4 * snapshot 9 j - 2 * snapshot 8 j - 2 * snapshot 7 j + 2 * snapshot 6 j = 0) i

theorem snapshot_mass : ∀ k : Fin 13, totalsMap classSize (snapshot k) =
    (([0,12122,2617,4807,11557,21007,23389,27391,33445,44263,68269,104335,154693,256359] : List ℕ)[k.val+1]! : ℤ) := by decide

-- The remaining hypotheses use only strips of height three and transitions of height four.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
theorem from_local_counts (c : Strip → Option ClassId)
    (start : ways 0 = liftClasses c (fun _ => 1))
    (sizes : ∀ i, totalsMap (fun _ : Strip => 1) (liftClasses c (indicator i)) = totalsMap classSize (indicator i))
    (edges : ∀ i, transfer (liftClasses c (indicator i)) = liftClasses c (quotientStep (indicator i))) :
    UniformCheck ∧ InitialCheck := by
  let L := liftClasses c
  have intertwines : transfer.comp L = L.comp quotientStep := by
    apply agree_on_indicators
    exact edges
  have mass : (totalsMap (fun _ : Strip => 1)).comp L = totalsMap classSize := by
    apply agree_on_indicators
    intro i
    simpa only [LinearMap.comp_apply, L] using sizes i
  have count (k : ℕ) (hk : k < 14) : ways k = L (snapshot k) := by
    induction k with
    | zero => simpa only [first_snapshot] using start
    | succ k ih =>
      rw [← transfer_ways, ih (by omega)]
      have a1 := LinearMap.congr_fun intertwines (snapshot k)
      change transfer (L (snapshot k)) = L (quotientStep (snapshot k)) at a1
      rw [a1]
      congr 1
      funext i
      exact snapshot_step ⟨k, by omega⟩ i
  constructor
  · unfold UniformCheck defect
    simp (disch := decide) only [count, ← map_nsmul, ← map_add, ← map_sub]
    rw [zero_defect, map_zero]
  · intro n hpos hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have ht : (a (k+1) : ℤ) = (([0,12122,2617,4807,11557,21007,23389,27391,33445,44263,68269,104335,154693,256359] : List ℕ)[k+1]! : ℤ) := calc
      _ = totalsMap (fun _ : Strip => 1) (ways k) := by simpa [totalsMap] using total k
      _ = totalsMap (fun _ : Strip => 1) (L (snapshot k)) := congrArg _ (count k (by omega))
      _ = totalsMap classSize (snapshot k) := by
        simpa only [LinearMap.comp_apply] using LinearMap.congr_fun mass (snapshot k)
      _ = _ := snapshot_mass ⟨k, by omega⟩
    exact_mod_cast ht

end A186564Certificate

/- Three ternary digits encode one column. The local predicate multiplies the two overlapping three-by-three matrices. -/
namespace A186564.Tiles

structure Triple where
  x : Nat
  y : Nat
  z : Nat
deriving Repr, DecidableEq

def decode (n : Nat) : Triple := ⟨n / 9, n / 3 % 3, n % 3⟩

def entry (r : Triple) (j : Fin 3) : Nat :=
  match j.val with
  | 0 => r.x
  | 1 => r.y
  | _ => r.z

def dot (r : Triple) (u v w : Nat) : Nat := r.x * u + r.y * v + r.z * w

def sameRow (r s a b c d : Triple) : Bool :=
  dot r b.x c.x d.x == dot s a.x b.x c.x &&
  dot r b.y c.y d.y == dot s a.y b.y c.y &&
  dot r b.z c.z d.z == dot s a.z b.z c.z

def legal (a b c d : Triple) : Bool :=
  sameRow a b a b c d && sameRow b c a b c d && sameRow c d a b c d

end A186564.Tiles

/- The predecessor table lists the admissible left column for each triple of right columns. -/
namespace A186564.Local
open A186564.Tiles

abbrev Col := Fin 27

private def tileByKeyPart0 (k : Nat) : List Col :=
  (if k < 3 then (if k < 1 then (if k = 0 then [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] else []) else (if k < 2 then (if k = 1 then [0,3,6,9,12,15,18,21,24] else []) else (if k = 2 then [0,3,6,9,12,15,18,21,24] else []))) else (if k < 4 then (if k = 3 then [0,3,6,9,12,15,18,21,24] else []) else (if k < 5 then (if k = 4 then [0,3,6,9,12,15,18,21,24] else []) else (if k = 5 then [0,3,6,9,12,15,18,21,24] else []))))

private def tileByKeyPart1 (k : Nat) : List Col :=
  (if k < 9 then (if k < 7 then (if k = 6 then [0,3,6,9,12,15,18,21,24] else []) else (if k < 8 then (if k = 7 then [0,3,6,9,12,15,18,21,24] else []) else (if k = 8 then [0,3,6,9,12,15,18,21,24] else []))) else (if k < 11 then (if k < 10 then (if k = 9 then [0] else []) else (if k = 10 then [0] else [])) else (if k < 12 then (if k = 11 then [0] else []) else (if k = 12 then [0] else []))))

private def tileByKeyPart2 (k : Nat) : List Col :=
  (if k < 16 then (if k < 14 then (if k = 13 then [0] else []) else (if k < 15 then (if k = 14 then [0] else []) else (if k = 15 then [0] else []))) else (if k < 17 then (if k = 16 then [0] else []) else (if k < 18 then (if k = 17 then [0] else []) else (if k = 18 then [0] else []))))

private def tileByKeyPart3 (k : Nat) : List Col :=
  (if k < 22 then (if k < 20 then (if k = 19 then [0] else []) else (if k < 21 then (if k = 20 then [0] else []) else (if k = 21 then [0] else []))) else (if k < 24 then (if k < 23 then (if k = 22 then [0] else []) else (if k = 23 then [0] else [])) else (if k < 25 then (if k = 24 then [0] else []) else (if k = 25 then [0] else []))))

private def tileByKeyPart4 (k : Nat) : List Col :=
  (if k < 88 then (if k < 82 then (if k = 26 then [0] else []) else (if k < 85 then (if k = 82 then [0,9,18] else []) else (if k = 85 then [0,9,18] else []))) else (if k < 91 then (if k = 88 then [0,9,18] else []) else (if k < 94 then (if k = 91 then [0] else []) else (if k = 94 then [0] else []))))

private def tileByKeyPart5 (k : Nat) : List Col :=
  (if k < 106 then (if k < 100 then (if k = 97 then [0] else []) else (if k < 103 then (if k = 100 then [0] else []) else (if k = 103 then [0] else []))) else (if k < 167 then (if k < 164 then (if k = 106 then [0] else []) else (if k = 164 then [0,9,18] else [])) else (if k < 170 then (if k = 167 then [0,9,18] else []) else (if k = 170 then [0,9,18] else []))))

private def tileByKeyPart6 (k : Nat) : List Col :=
  (if k < 182 then (if k < 176 then (if k = 173 then [0] else []) else (if k < 179 then (if k = 176 then [0] else []) else (if k = 179 then [0] else []))) else (if k < 188 then (if k < 185 then (if k = 182 then [0] else []) else (if k = 185 then [0] else [])) else (if k < 243 then (if k = 188 then [0] else []) else (if k = 243 then [0] else []))))

private def tileByKeyPart7 (k : Nat) : List Col :=
  (if k < 255 then (if k < 249 then (if k = 246 then [0] else []) else (if k < 252 then (if k = 249 then [0] else []) else (if k = 252 then [0] else []))) else (if k < 261 then (if k < 258 then (if k = 255 then [0] else []) else (if k = 258 then [0] else [])) else (if k < 264 then (if k = 261 then [0] else []) else (if k = 264 then [0] else []))))

private def tileByKeyPart8 (k : Nat) : List Col :=
  (if k < 331 then (if k < 325 then (if k = 267 then [0] else []) else (if k < 328 then (if k = 325 then [0] else []) else (if k = 328 then [0] else []))) else (if k < 334 then (if k = 331 then [0] else []) else (if k < 337 then (if k = 334 then [0] else []) else (if k = 337 then [0] else []))))

private def tileByKeyPart9 (k : Nat) : List Col :=
  (if k < 349 then (if k < 343 then (if k = 340 then [0] else []) else (if k < 346 then (if k = 343 then [0] else []) else (if k = 346 then [0] else []))) else (if k < 410 then (if k < 407 then (if k = 349 then [0] else []) else (if k = 407 then [0] else [])) else (if k < 413 then (if k = 410 then [0] else []) else (if k = 413 then [0] else []))))

private def tileByKeyPart10 (k : Nat) : List Col :=
  (if k < 425 then (if k < 419 then (if k = 416 then [0] else []) else (if k < 422 then (if k = 419 then [0] else []) else (if k = 422 then [0] else []))) else (if k < 431 then (if k < 428 then (if k = 425 then [0] else []) else (if k = 428 then [0] else [])) else (if k < 486 then (if k = 431 then [0] else []) else (if k = 486 then [0] else []))))

private def tileByKeyPart11 (k : Nat) : List Col :=
  (if k < 498 then (if k < 492 then (if k = 489 then [0] else []) else (if k < 495 then (if k = 492 then [0] else []) else (if k = 495 then [0] else []))) else (if k < 504 then (if k < 501 then (if k = 498 then [0] else []) else (if k = 501 then [0] else [])) else (if k < 507 then (if k = 504 then [0] else []) else (if k = 507 then [0] else []))))

private def tileByKeyPart12 (k : Nat) : List Col :=
  (if k < 574 then (if k < 568 then (if k = 510 then [0] else []) else (if k < 571 then (if k = 568 then [0] else []) else (if k = 571 then [0] else []))) else (if k < 577 then (if k = 574 then [0] else []) else (if k < 580 then (if k = 577 then [0] else []) else (if k = 580 then [0] else []))))

private def tileByKeyPart13 (k : Nat) : List Col :=
  (if k < 592 then (if k < 586 then (if k = 583 then [0] else []) else (if k < 589 then (if k = 586 then [0] else []) else (if k = 589 then [0] else []))) else (if k < 653 then (if k < 650 then (if k = 592 then [0] else []) else (if k = 650 then [0] else [])) else (if k < 656 then (if k = 653 then [0] else []) else (if k = 656 then [0] else []))))

private def tileByKeyPart14 (k : Nat) : List Col :=
  (if k < 668 then (if k < 662 then (if k = 659 then [0] else []) else (if k < 665 then (if k = 662 then [0] else []) else (if k = 665 then [0] else []))) else (if k < 674 then (if k < 671 then (if k = 668 then [0] else []) else (if k = 671 then [0] else [])) else (if k < 729 then (if k = 674 then [0] else []) else (if k = 729 then [0,1,2,3,4,5,6,7,8] else []))))

private def tileByKeyPart15 (k : Nat) : List Col :=
  (if k < 893 then (if k < 811 then (if k = 757 then [1,3,9] else []) else (if k < 842 then (if k = 811 then [3] else []) else (if k = 842 then [3] else []))) else (if k < 1012 then (if k < 975 then (if k = 893 then [3] else []) else (if k = 975 then [3] else [])) else (if k < 1057 then (if k = 1012 then [3] else []) else (if k = 1057 then [3] else []))))

private def tileByKeyPart16 (k : Nat) : List Col :=
  (if k < 1267 then (if k < 1139 then (if k = 1097 then [3] else []) else (if k < 1221 then (if k = 1139 then [3] else []) else (if k = 1221 then [3] else []))) else (if k < 1303 then (if k = 1267 then [3] else []) else (if k < 1385 then (if k = 1303 then [3] else []) else (if k = 1385 then [3] else []))))

private def tileByKeyPart17 (k : Nat) : List Col :=
  (if k < 1622 then (if k < 1514 then (if k = 1458 then [0,1,2,3,4,5,6,7,8] else []) else (if k < 1540 then (if k = 1514 then [2,4,6,10,12,18] else []) else (if k = 1540 then [6] else []))) else (if k < 1769 then (if k < 1704 then (if k = 1622 then [6] else []) else (if k = 1704 then [6] else [])) else (if k < 1786 then (if k = 1769 then [6] else []) else (if k = 1786 then [6] else []))))

private def tileByKeyPart18 (k : Nat) : List Col :=
  (if k < 2032 then (if k < 1950 then (if k = 1868 then [6] else []) else (if k < 2024 then (if k = 1950 then [6] else []) else (if k = 2024 then [6] else []))) else (if k < 2114 then (if k = 2032 then [6] else []) else (if k < 2187 then (if k = 2114 then [6] else []) else (if k = 2187 then [9,10,11,12,13,14,15,16,17] else []))))

private def tileByKeyPart19 (k : Nat) : List Col :=
  (if k < 2215 then (if k < 2189 then (if k = 2188 then [9,12,15] else []) else (if k < 2214 then (if k = 2189 then [9,12,15] else []) else (if k = 2214 then [9,10,11] else []))) else (if k < 2217 then (if k < 2216 then (if k = 2215 then [9] else []) else (if k = 2216 then [9] else [])) else (if k < 2218 then (if k = 2217 then [1,9] else []) else (if k = 2218 then [9] else []))))

private def tileByKeyPart20 (k : Nat) : List Col :=
  (if k < 2222 then (if k < 2220 then (if k = 2219 then [9] else []) else (if k < 2221 then (if k = 2220 then [9] else []) else (if k = 2221 then [9] else []))) else (if k < 2223 then (if k = 2222 then [9] else []) else (if k < 2224 then (if k = 2223 then [9] else []) else (if k = 2224 then [9] else []))))

private def tileByKeyPart21 (k : Nat) : List Col :=
  (if k < 2228 then (if k < 2226 then (if k = 2225 then [9] else []) else (if k < 2227 then (if k = 2226 then [9] else []) else (if k = 2227 then [9] else []))) else (if k < 2230 then (if k < 2229 then (if k = 2228 then [9] else []) else (if k = 2229 then [9] else [])) else (if k < 2231 then (if k = 2230 then [9] else []) else (if k = 2231 then [9] else []))))

private def tileByKeyPart22 (k : Nat) : List Col :=
  (if k < 2235 then (if k < 2233 then (if k = 2232 then [9] else []) else (if k < 2234 then (if k = 2233 then [9] else []) else (if k = 2234 then [9] else []))) else (if k < 2237 then (if k < 2236 then (if k = 2235 then [9] else []) else (if k = 2236 then [9] else [])) else (if k < 2238 then (if k = 2237 then [9] else []) else (if k = 2238 then [9] else []))))

private def tileByKeyPart23 (k : Nat) : List Col :=
  (if k < 2271 then (if k < 2240 then (if k = 2239 then [9] else []) else (if k < 2269 then (if k = 2240 then [9] else []) else (if k = 2269 then [3,9] else []))) else (if k < 2351 then (if k < 2277 then (if k = 2271 then [1,3,9] else []) else (if k = 2277 then [3] else [])) else (if k < 2356 then (if k = 2351 then [9] else []) else (if k = 2356 then [9] else []))))

private def tileByKeyPart24 (k : Nat) : List Col :=
  (if k < 2597 then (if k < 2515 then (if k = 2433 then [9] else []) else (if k < 2526 then (if k = 2515 then [9] else []) else (if k = 2526 then [9] else []))) else (if k < 2679 then (if k = 2597 then [9] else []) else (if k < 2761 then (if k = 2679 then [9] else []) else (if k = 2761 then [9] else []))))

private def tileByKeyPart25 (k : Nat) : List Col :=
  (if k < 2972 then (if k < 2916 then (if k = 2843 then [9] else []) else (if k < 2943 then (if k = 2916 then [9,10,11,12,13,14,15,16,17] else []) else (if k = 2943 then [12,13,14] else []))) else (if k < 3028 then (if k < 2998 then (if k = 2972 then [10,12] else []) else (if k = 2998 then [7,12] else [])) else (if k < 3080 then (if k = 3028 then [2,4,6,10,12,18] else []) else (if k = 3080 then [12] else []))))

private def tileByKeyPart26 (k : Nat) : List Col :=
  (if k < 3236 then (if k < 3162 then (if k = 3113 then [12] else []) else (if k < 3198 then (if k = 3162 then [12] else []) else (if k = 3198 then [12] else []))) else (if k < 3283 then (if k < 3244 then (if k = 3236 then [12] else []) else (if k = 3244 then [12] else [])) else (if k < 3326 then (if k = 3283 then [12] else []) else (if k = 3326 then [12] else []))))

private def tileByKeyPart27 (k : Nat) : List Col :=
  (if k < 3572 then (if k < 3453 then (if k = 3408 then [12] else []) else (if k < 3490 then (if k = 3453 then [12] else []) else (if k = 3490 then [12] else []))) else (if k < 3672 then (if k < 3645 then (if k = 3572 then [12] else []) else (if k = 3645 then [9,10,11,12,13,14,15,16,17] else [])) else (if k < 3700 then (if k = 3672 then [15,16,17] else []) else (if k = 3700 then [14,15] else []))))

private def tileByKeyPart28 (k : Nat) : List Col :=
  (if k < 3839 then (if k < 3785 then (if k = 3727 then [15] else []) else (if k < 3809 then (if k = 3785 then [5,7,11,13,15,19,21] else []) else (if k = 3809 then [15] else []))) else (if k < 3891 then (if k = 3839 then [7,15] else []) else (if k < 3955 then (if k = 3891 then [15] else []) else (if k = 3955 then [15] else []))))

private def tileByKeyPart29 (k : Nat) : List Col :=
  (if k < 4137 then (if k < 4040 then (if k = 3973 then [15] else []) else (if k < 4055 then (if k = 4040 then [15] else []) else (if k = 4055 then [15] else []))) else (if k < 4210 then (if k < 4173 then (if k = 4137 then [15] else []) else (if k = 4173 then [15] else [])) else (if k < 4219 then (if k = 4210 then [15] else []) else (if k = 4219 then [15] else []))))

private def tileByKeyPart30 (k : Nat) : List Col :=
  (if k < 4376 then (if k < 4374 then (if k = 4301 then [15] else []) else (if k < 4375 then (if k = 4374 then [18,19,20,21,22,23,24,25,26] else []) else (if k = 4375 then [18,21,24] else []))) else (if k < 4429 then (if k < 4428 then (if k = 4376 then [18,21,24] else []) else (if k = 4428 then [18,19,20] else [])) else (if k < 4430 then (if k = 4429 then [18] else []) else (if k = 4430 then [18] else []))))

private def tileByKeyPart31 (k : Nat) : List Col :=
  (if k < 4434 then (if k < 4432 then (if k = 4431 then [11,18] else []) else (if k < 4433 then (if k = 4432 then [18] else []) else (if k = 4433 then [18] else []))) else (if k < 4436 then (if k < 4435 then (if k = 4434 then [2,10,18] else []) else (if k = 4435 then [18] else [])) else (if k < 4437 then (if k = 4436 then [18] else []) else (if k = 4437 then [18] else []))))

private def tileByKeyPart32 (k : Nat) : List Col :=
  (if k < 4441 then (if k < 4439 then (if k = 4438 then [18] else []) else (if k < 4440 then (if k = 4439 then [18] else []) else (if k = 4440 then [18] else []))) else (if k < 4442 then (if k = 4441 then [18] else []) else (if k < 4443 then (if k = 4442 then [18] else []) else (if k = 4443 then [18] else []))))

private def tileByKeyPart33 (k : Nat) : List Col :=
  (if k < 4447 then (if k < 4445 then (if k = 4444 then [18] else []) else (if k < 4446 then (if k = 4445 then [18] else []) else (if k = 4446 then [18] else []))) else (if k < 4449 then (if k < 4448 then (if k = 4447 then [18] else []) else (if k = 4448 then [18] else [])) else (if k < 4450 then (if k = 4449 then [18] else []) else (if k = 4450 then [18] else []))))

private def tileByKeyPart34 (k : Nat) : List Col :=
  (if k < 4454 then (if k < 4452 then (if k = 4451 then [18] else []) else (if k < 4453 then (if k = 4452 then [18] else []) else (if k = 4453 then [18] else []))) else (if k < 4456 then (if k = 4454 then [18] else []) else (if k < 4538 then (if k = 4456 then [15,18] else []) else (if k = 4538 then [6,12,18] else []))))

private def tileByKeyPart35 (k : Nat) : List Col :=
  (if k < 4548 then (if k < 4542 then (if k = 4540 then [6,12,18] else []) else (if k < 4546 then (if k = 4542 then [2,4,6,10,12,18] else []) else (if k = 4546 then [6] else []))) else (if k < 4620 then (if k < 4554 then (if k = 4548 then [6] else []) else (if k = 4554 then [6] else [])) else (if k < 4650 then (if k = 4620 then [18] else []) else (if k = 4650 then [10] else []))))

private def tileByKeyPart36 (k : Nat) : List Col :=
  (if k < 4948 then (if k < 4784 then (if k = 4702 then [18] else []) else (if k < 4866 then (if k = 4784 then [18] else []) else (if k = 4866 then [18] else []))) else (if k < 5030 then (if k = 4948 then [18] else []) else (if k < 5103 then (if k = 5030 then [18] else []) else (if k = 5103 then [18,19,20,21,22,23,24,25,26] else []))))

private def tileByKeyPart37 (k : Nat) : List Col :=
  (if k < 5245 then (if k < 5185 then (if k = 5157 then [21,22,23] else []) else (if k < 5214 then (if k = 5185 then [21] else []) else (if k = 5214 then [16,21] else []))) else (if k < 5299 then (if k < 5267 then (if k = 5245 then [5,13,21] else []) else (if k = 5267 then [21] else [])) else (if k < 5349 then (if k = 5299 then [5,7,11,13,15,19,21] else []) else (if k = 5349 then [21] else []))))

private def tileByKeyPart38 (k : Nat) : List Col :=
  (if k < 5469 then (if k < 5431 then (if k = 5421 then [21] else []) else (if k < 5461 then (if k = 5431 then [21] else []) else (if k = 5461 then [13] else []))) else (if k < 5595 then (if k < 5513 then (if k = 5469 then [21] else []) else (if k = 5513 then [21] else [])) else (if k < 5677 then (if k = 5595 then [21] else []) else (if k = 5677 then [21] else []))))

private def tileByKeyPart39 (k : Nat) : List Col :=
  (if k < 5914 then (if k < 5832 then (if k = 5759 then [21] else []) else (if k < 5886 then (if k = 5832 then [18,19,20,21,22,23,24,25,26] else []) else (if k = 5886 then [24,25,26] else []))) else (if k < 5996 then (if k < 5971 then (if k = 5914 then [24] else []) else (if k = 5971 then [17,24] else [])) else (if k < 6056 then (if k = 5996 then [24] else []) else (if k = 6056 then [8,14,16,20,22,24] else []))))

private def tileByKeyPart40 (k : Nat) : List Col :=
  (if k < 6226 then (if k < 6141 then (if k = 6078 then [24] else []) else (if k < 6160 then (if k = 6141 then [24] else []) else (if k = 6160 then [24] else []))) else (if k < 6242 then (if k = 6226 then [24] else []) else (if k < 6272 then (if k = 6242 then [24] else []) else (if k = 6272 then [16] else []))))

private def tileByKeyPart41 (k : Nat) : List Col :=
  (if k < 6488 then (if k < 6396 then (if k = 6324 then [24] else []) else (if k < 6406 then (if k = 6396 then [24] else []) else (if k = 6406 then [24] else []))) else (if k < 6651 then (if k < 6643 then (if k = 6488 then [24] else []) else (if k = 6643 then [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] else [])) else (if k < 6652 then (if k = 6651 then [3] else []) else (if k = 6652 then [0] else []))))

private def tileByKeyPart42 (k : Nat) : List Col :=
  (if k < 6813 then (if k < 6805 then (if k = 6661 then [0] else []) else (if k < 6807 then (if k = 6805 then [9] else []) else (if k = 6807 then [9] else []))) else (if k < 6898 then (if k < 6889 then (if k = 6813 then [9] else []) else (if k = 6889 then [0] else [])) else (if k < 6907 then (if k = 6898 then [0] else []) else (if k = 6907 then [0] else []))))

private def tileByKeyPart43 (k : Nat) : List Col :=
  (if k < 7462 then (if k < 7144 then (if k = 7135 then [0] else []) else (if k < 7153 then (if k = 7144 then [0] else []) else (if k = 7153 then [0] else []))) else (if k < 7570 then (if k < 7536 then (if k = 7462 then [6] else []) else (if k = 7536 then [13] else [])) else (if k < 7618 then (if k = 7570 then [10] else []) else (if k = 7618 then [4] else []))))

private def tileByKeyPart44 (k : Nat) : List Col :=
  (if k < 8347 then (if k < 8265 then (if k = 7655 then [1] else []) else (if k < 8327 then (if k = 8265 then [17] else []) else (if k = 8327 then [11] else []))) else (if k < 8593 then (if k = 8347 then [8] else []) else (if k < 8865 then (if k = 8593 then [7] else []) else (if k = 8865 then [13] else []))))

private def tileByKeyPart45 (k : Nat) : List Col :=
  (if k < 8994 then (if k < 8868 then (if k = 8866 then [10] else []) else (if k < 8869 then (if k = 8868 then [4] else []) else (if k = 8869 then [1] else []))) else (if k < 9076 then (if k < 9074 then (if k = 8994 then [21] else []) else (if k = 9074 then [12] else [])) else (if k < 9078 then (if k = 9076 then [12] else []) else (if k = 9078 then [12] else []))))

private def tileByKeyPart46 (k : Nat) : List Col :=
  (if k < 9158 then (if k < 9084 then (if k = 9082 then [12] else []) else (if k < 9090 then (if k = 9084 then [12] else []) else (if k = 9090 then [12] else []))) else (if k < 9679 then (if k < 9169 then (if k = 9158 then [3] else []) else (if k = 9169 then [3] else [])) else (if k < 9723 then (if k = 9679 then [7] else []) else (if k = 9723 then [25] else []))))

private def tileByKeyPart47 (k : Nat) : List Col :=
  (if k < 9887 then (if k < 9805 then (if k = 9756 then [22] else []) else (if k < 9841 then (if k = 9805 then [16] else []) else (if k = 9841 then [13] else []))) else (if k < 9926 then (if k < 9895 then (if k = 9887 then [7] else []) else (if k = 9895 then [15] else [])) else (if k < 10513 then (if k = 9926 then [4] else []) else (if k = 10513 then [23] else []))))

private def tileByKeyPart48 (k : Nat) : List Col :=
  (if k < 11080 then (if k < 10816 then (if k = 10598 then [14] else []) else (if k < 11079 then (if k = 10816 then [16] else []) else (if k = 11079 then [23] else []))) else (if k < 11082 then (if k = 11080 then [20] else []) else (if k < 11083 then (if k = 11082 then [14] else []) else (if k = 11083 then [11] else []))))

private def tileByKeyPart49 (k : Nat) : List Col :=
  (if k < 11095 then (if k < 11086 then (if k = 11085 then [5] else []) else (if k < 11089 then (if k = 11086 then [2] else []) else (if k = 11089 then [19] else []))) else (if k < 11301 then (if k < 11263 then (if k = 11095 then [10] else []) else (if k = 11263 then [24] else [])) else (if k < 11345 then (if k = 11301 then [13] else []) else (if k = 11345 then [15] else []))))

private def tileByKeyPart50 (k : Nat) : List Col :=
  (if k < 11355 then (if k < 11351 then (if k = 11347 then [15] else []) else (if k < 11353 then (if k = 11351 then [15] else []) else (if k = 11353 then [15] else []))) else (if k < 11361 then (if k < 11359 then (if k = 11355 then [15] else []) else (if k = 11359 then [15] else [])) else (if k < 11509 then (if k = 11361 then [15] else []) else (if k = 11509 then [21] else []))))

private def tileByKeyPart51 (k : Nat) : List Col :=
  (if k < 12064 then (if k < 11896 then (if k = 11517 then [21] else []) else (if k < 12027 then (if k = 11896 then [8] else []) else (if k = 12027 then [25] else []))) else (if k < 12328 then (if k < 12112 then (if k = 12064 then [22] else []) else (if k = 12112 then [16] else [])) else (if k < 12784 then (if k = 12328 then [24] else []) else (if k = 12784 then [26] else []))))

private def tileByKeyPart52 (k : Nat) : List Col :=
  (if k < 13294 then (if k < 13039 then (if k = 12869 then [17] else []) else (if k < 13286 then (if k = 13039 then [25] else []) else (if k = 13286 then [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] else []))) else (if k < 13295 then (if k = 13294 then [6] else []) else (if k < 13302 then (if k = 13295 then [0] else []) else (if k = 13302 then [6] else []))))

private def tileByKeyPart53 (k : Nat) : List Col :=
  (if k < 13456 then (if k < 13304 then (if k = 13303 then [3] else []) else (if k < 13450 then (if k = 13304 then [0] else []) else (if k = 13450 then [18] else []))) else (if k < 13541 then (if k < 13532 then (if k = 13456 then [18] else []) else (if k = 13532 then [0] else [])) else (if k < 13550 then (if k = 13541 then [0] else []) else (if k = 13550 then [0] else []))))

private def tileByKeyPart54 (k : Nat) : List Col :=
  (if k < 13618 then (if k < 13612 then (if k = 13610 then [18] else []) else (if k < 13614 then (if k = 13612 then [18] else []) else (if k = 13614 then [18] else []))) else (if k < 13626 then (if k < 13620 then (if k = 13618 then [18] else []) else (if k = 13620 then [18] else [])) else (if k < 13696 then (if k = 13626 then [18] else []) else (if k = 13696 then [9] else []))))

private def tileByKeyPart55 (k : Nat) : List Col :=
  (if k < 13796 then (if k < 13778 then (if k = 13711 then [9] else []) else (if k < 13787 then (if k = 13778 then [0] else []) else (if k = 13787 then [0] else []))) else (if k < 14261 then (if k < 14179 then (if k = 13796 then [0] else []) else (if k = 14179 then [23] else [])) else (if k < 14343 then (if k = 14261 then [5] else []) else (if k = 14343 then [22] else []))))

private def tileByKeyPart56 (k : Nat) : List Col :=
  (if k < 14507 then (if k < 14425 then (if k = 14383 then [19] else []) else (if k < 14468 then (if k = 14425 then [13] else []) else (if k = 14468 then [10] else []))) else (if k < 15072 then (if k = 14507 then [4] else []) else (if k < 15140 then (if k = 15072 then [26] else []) else (if k = 15140 then [20] else []))))

private def tileByKeyPart57 (k : Nat) : List Col :=
  (if k < 15509 then (if k < 15236 then (if k = 15154 then [17] else []) else (if k < 15508 then (if k = 15236 then [8] else []) else (if k = 15508 then [17] else []))) else (if k < 15517 then (if k < 15516 then (if k = 15509 then [11] else []) else (if k = 15516 then [16] else [])) else (if k < 15518 then (if k = 15517 then [13] else []) else (if k = 15518 then [10] else []))))

private def tileByKeyPart58 (k : Nat) : List Col :=
  (if k < 15719 then (if k < 15520 then (if k = 15519 then [7] else []) else (if k < 15521 then (if k = 15520 then [4] else []) else (if k = 15521 then [1] else []))) else (if k < 15735 then (if k < 15727 then (if k = 15719 then [15] else []) else (if k = 15727 then [15] else [])) else (if k < 15881 then (if k = 15735 then [15] else []) else (if k = 15881 then [21] else []))))

private def tileByKeyPart59 (k : Nat) : List Col :=
  (if k < 15891 then (if k < 15887 then (if k = 15883 then [21] else []) else (if k < 15889 then (if k = 15887 then [21] else []) else (if k = 15889 then [21] else []))) else (if k < 15897 then (if k < 15895 then (if k = 15891 then [21] else []) else (if k = 15895 then [21] else [])) else (if k < 15965 then (if k = 15897 then [21] else []) else (if k = 15965 then [12] else []))))

private def tileByKeyPart60 (k : Nat) : List Col :=
  (if k < 16654 then (if k < 16484 then (if k = 15982 then [12] else []) else (if k < 16612 then (if k = 16484 then [14] else []) else (if k = 16612 then [25] else []))) else (if k < 16694 then (if k = 16654 then [22] else []) else (if k < 16739 then (if k = 16694 then [16] else []) else (if k = 16739 then [13] else []))))

private def tileByKeyPart61 (k : Nat) : List Col :=
  (if k < 17731 then (if k < 17459 then (if k = 17411 then [23] else []) else (if k < 17730 then (if k = 17459 then [17] else []) else (if k = 17730 then [26] else []))) else (if k < 17733 then (if k < 17732 then (if k = 17731 then [23] else []) else (if k = 17732 then [20] else [])) else (if k < 17734 then (if k = 17733 then [17] else []) else (if k = 17734 then [14] else []))))

private def tileByKeyPart62 (k : Nat) : List Col :=
  (if k < 17738 then (if k < 17736 then (if k = 17735 then [11] else []) else (if k < 17737 then (if k = 17736 then [8] else []) else (if k = 17737 then [5] else []))) else (if k < 18152 then (if k < 17952 then (if k = 17738 then [2] else []) else (if k = 17952 then [16] else [])) else (if k < 18158 then (if k = 18152 then [24] else []) else (if k = 18158 then [24] else []))))

private def tileByKeyPart63 (k : Nat) : List Col :=
  (if k < 18168 then (if k < 18164 then (if k = 18160 then [24] else []) else (if k < 18166 then (if k = 18164 then [24] else []) else (if k = 18166 then [24] else []))) else (if k < 18925 then (if k < 18707 then (if k = 18168 then [24] else []) else (if k = 18707 then [23] else [])) else (if k < 19682 then (if k = 18925 then [25] else []) else (if k = 19682 then [26] else []))))

def tileByKey (k : Nat) : List Col :=
  (if k < 4438 then (if k < 1097 then (if k < 267 then (if k < 26 then (if k < 13 then (if k < 6 then tileByKeyPart0 k else tileByKeyPart1 k) else (if k < 19 then tileByKeyPart2 k else tileByKeyPart3 k)) else (if k < 173 then (if k < 97 then tileByKeyPart4 k else tileByKeyPart5 k) else (if k < 246 then tileByKeyPart6 k else tileByKeyPart7 k))) else (if k < 510 then (if k < 416 then (if k < 340 then tileByKeyPart8 k else tileByKeyPart9 k) else (if k < 489 then tileByKeyPart10 k else tileByKeyPart11 k)) else (if k < 659 then (if k < 583 then tileByKeyPart12 k else tileByKeyPart13 k) else (if k < 757 then tileByKeyPart14 k else tileByKeyPart15 k)))) else (if k < 2433 then (if k < 2219 then (if k < 1868 then (if k < 1458 then tileByKeyPart16 k else tileByKeyPart17 k) else (if k < 2188 then tileByKeyPart18 k else tileByKeyPart19 k)) else (if k < 2232 then (if k < 2225 then tileByKeyPart20 k else tileByKeyPart21 k) else (if k < 2239 then tileByKeyPart22 k else tileByKeyPart23 k))) else (if k < 3727 then (if k < 3113 then (if k < 2843 then tileByKeyPart24 k else tileByKeyPart25 k) else (if k < 3408 then tileByKeyPart26 k else tileByKeyPart27 k)) else (if k < 4301 then (if k < 3973 then tileByKeyPart28 k else tileByKeyPart29 k) else (if k < 4431 then tileByKeyPart30 k else tileByKeyPart31 k))))) else (if k < 10598 then (if k < 6078 then (if k < 4702 then (if k < 4451 then (if k < 4444 then tileByKeyPart32 k else tileByKeyPart33 k) else (if k < 4540 then tileByKeyPart34 k else tileByKeyPart35 k)) else (if k < 5421 then (if k < 5157 then tileByKeyPart36 k else tileByKeyPart37 k) else (if k < 5759 then tileByKeyPart38 k else tileByKeyPart39 k))) else (if k < 7655 then (if k < 6661 then (if k < 6324 then tileByKeyPart40 k else tileByKeyPart41 k) else (if k < 7135 then tileByKeyPart42 k else tileByKeyPart43 k)) else (if k < 9082 then (if k < 8866 then tileByKeyPart44 k else tileByKeyPart45 k) else (if k < 9756 then tileByKeyPart46 k else tileByKeyPart47 k)))) else (if k < 14383 then (if k < 12869 then (if k < 11347 then (if k < 11085 then tileByKeyPart48 k else tileByKeyPart49 k) else (if k < 11517 then tileByKeyPart50 k else tileByKeyPart51 k)) else (if k < 13610 then (if k < 13303 then tileByKeyPart52 k else tileByKeyPart53 k) else (if k < 13711 then tileByKeyPart54 k else tileByKeyPart55 k))) else (if k < 15982 then (if k < 15519 then (if k < 15154 then tileByKeyPart56 k else tileByKeyPart57 k) else (if k < 15883 then tileByKeyPart58 k else tileByKeyPart59 k)) else (if k < 17735 then (if k < 17411 then tileByKeyPart60 k else tileByKeyPart61 k) else (if k < 18160 then tileByKeyPart62 k else tileByKeyPart63 k))))))

def predecessors (b c d : Col) : List Col := tileByKey (b.val*729+c.val*27+d.val)

def test (a b c d : Col) : Bool := legal (decode a) (decode b) (decode c) (decode d)

def sliceOK (b : Col) : Bool := (List.finRange 27).all (fun c =>
  (List.finRange 27).all (fun d => predecessors b c d ==
    (List.finRange 27).filter (fun a => test a b c d)))

def isTile (a b c d : Col) := (predecessors b c d).contains a
end A186564.Local

/- Exhaust all four-column tiles to certify the predecessor table against direct multiplication. -/
namespace A186564.Local
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile0Certificate : PLift (sliceOK 0 = true) := by
  constructor
  decide +kernel

private theorem tile0 : sliceOK 0 = true := tile0Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile1Certificate : PLift (sliceOK 1 = true) := by
  constructor
  decide +kernel

private theorem tile1 : sliceOK 1 = true := tile1Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile2Certificate : PLift (sliceOK 2 = true) := by
  constructor
  decide +kernel

private theorem tile2 : sliceOK 2 = true := tile2Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile3Certificate : PLift (sliceOK 3 = true) := by
  constructor
  decide +kernel

private theorem tile3 : sliceOK 3 = true := tile3Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile4Certificate : PLift (sliceOK 4 = true) := by
  constructor
  decide +kernel

private theorem tile4 : sliceOK 4 = true := tile4Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile5Certificate : PLift (sliceOK 5 = true) := by
  constructor
  decide +kernel

private theorem tile5 : sliceOK 5 = true := tile5Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile6Certificate : PLift (sliceOK 6 = true) := by
  constructor
  decide +kernel

private theorem tile6 : sliceOK 6 = true := tile6Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile7Certificate : PLift (sliceOK 7 = true) := by
  constructor
  decide +kernel

private theorem tile7 : sliceOK 7 = true := tile7Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile8Certificate : PLift (sliceOK 8 = true) := by
  constructor
  decide +kernel

private theorem tile8 : sliceOK 8 = true := tile8Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile9Certificate : PLift (sliceOK 9 = true) := by
  constructor
  decide +kernel

private theorem tile9 : sliceOK 9 = true := tile9Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile10Certificate : PLift (sliceOK 10 = true) := by
  constructor
  decide +kernel

private theorem tile10 : sliceOK 10 = true := tile10Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile11Certificate : PLift (sliceOK 11 = true) := by
  constructor
  decide +kernel

private theorem tile11 : sliceOK 11 = true := tile11Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile12Certificate : PLift (sliceOK 12 = true) := by
  constructor
  decide +kernel

private theorem tile12 : sliceOK 12 = true := tile12Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile13Certificate : PLift (sliceOK 13 = true) := by
  constructor
  decide +kernel

private theorem tile13 : sliceOK 13 = true := tile13Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile14Certificate : PLift (sliceOK 14 = true) := by
  constructor
  decide +kernel

private theorem tile14 : sliceOK 14 = true := tile14Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile15Certificate : PLift (sliceOK 15 = true) := by
  constructor
  decide +kernel

private theorem tile15 : sliceOK 15 = true := tile15Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile16Certificate : PLift (sliceOK 16 = true) := by
  constructor
  decide +kernel

private theorem tile16 : sliceOK 16 = true := tile16Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile17Certificate : PLift (sliceOK 17 = true) := by
  constructor
  decide +kernel

private theorem tile17 : sliceOK 17 = true := tile17Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile18Certificate : PLift (sliceOK 18 = true) := by
  constructor
  decide +kernel

private theorem tile18 : sliceOK 18 = true := tile18Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile19Certificate : PLift (sliceOK 19 = true) := by
  constructor
  decide +kernel

private theorem tile19 : sliceOK 19 = true := tile19Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile20Certificate : PLift (sliceOK 20 = true) := by
  constructor
  decide +kernel

private theorem tile20 : sliceOK 20 = true := tile20Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile21Certificate : PLift (sliceOK 21 = true) := by
  constructor
  decide +kernel

private theorem tile21 : sliceOK 21 = true := tile21Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile22Certificate : PLift (sliceOK 22 = true) := by
  constructor
  decide +kernel

private theorem tile22 : sliceOK 22 = true := tile22Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile23Certificate : PLift (sliceOK 23 = true) := by
  constructor
  decide +kernel

private theorem tile23 : sliceOK 23 = true := tile23Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile24Certificate : PLift (sliceOK 24 = true) := by
  constructor
  decide +kernel

private theorem tile24 : sliceOK 24 = true := tile24Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile25Certificate : PLift (sliceOK 25 = true) := by
  constructor
  decide +kernel

private theorem tile25 : sliceOK 25 = true := tile25Certificate.down

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private def tile26Certificate : PLift (sliceOK 26 = true) := by
  constructor
  decide +kernel

private theorem tile26 : sliceOK 26 = true := tile26Certificate.down

theorem predecessors_eq (b c d : Col) : predecessors b c d =
    (List.finRange 27).filter (fun a => test a b c d) := by
  have table : ∀ n : Nat, n < 27 → ∀ x : Col, x.val = n → sliceOK x = true := by
    intro n hn x hx

    by_cases h0 : n = 0
    · have he : x = (0 : Col) := Fin.ext (hx.trans h0)
      rw [he]
      exact tile0

    by_cases h1 : n = 1
    · have he : x = (1 : Col) := Fin.ext (hx.trans h1)
      rw [he]
      exact tile1

    by_cases h2 : n = 2
    · have he : x = (2 : Col) := Fin.ext (hx.trans h2)
      rw [he]
      exact tile2

    by_cases h3 : n = 3
    · have he : x = (3 : Col) := Fin.ext (hx.trans h3)
      rw [he]
      exact tile3

    by_cases h4 : n = 4
    · have he : x = (4 : Col) := Fin.ext (hx.trans h4)
      rw [he]
      exact tile4

    by_cases h5 : n = 5
    · have he : x = (5 : Col) := Fin.ext (hx.trans h5)
      rw [he]
      exact tile5

    by_cases h6 : n = 6
    · have he : x = (6 : Col) := Fin.ext (hx.trans h6)
      rw [he]
      exact tile6

    by_cases h7 : n = 7
    · have he : x = (7 : Col) := Fin.ext (hx.trans h7)
      rw [he]
      exact tile7

    by_cases h8 : n = 8
    · have he : x = (8 : Col) := Fin.ext (hx.trans h8)
      rw [he]
      exact tile8

    by_cases h9 : n = 9
    · have he : x = (9 : Col) := Fin.ext (hx.trans h9)
      rw [he]
      exact tile9

    by_cases h10 : n = 10
    · have he : x = (10 : Col) := Fin.ext (hx.trans h10)
      rw [he]
      exact tile10

    by_cases h11 : n = 11
    · have he : x = (11 : Col) := Fin.ext (hx.trans h11)
      rw [he]
      exact tile11

    by_cases h12 : n = 12
    · have he : x = (12 : Col) := Fin.ext (hx.trans h12)
      rw [he]
      exact tile12

    by_cases h13 : n = 13
    · have he : x = (13 : Col) := Fin.ext (hx.trans h13)
      rw [he]
      exact tile13

    by_cases h14 : n = 14
    · have he : x = (14 : Col) := Fin.ext (hx.trans h14)
      rw [he]
      exact tile14

    by_cases h15 : n = 15
    · have he : x = (15 : Col) := Fin.ext (hx.trans h15)
      rw [he]
      exact tile15

    by_cases h16 : n = 16
    · have he : x = (16 : Col) := Fin.ext (hx.trans h16)
      rw [he]
      exact tile16

    by_cases h17 : n = 17
    · have he : x = (17 : Col) := Fin.ext (hx.trans h17)
      rw [he]
      exact tile17

    by_cases h18 : n = 18
    · have he : x = (18 : Col) := Fin.ext (hx.trans h18)
      rw [he]
      exact tile18

    by_cases h19 : n = 19
    · have he : x = (19 : Col) := Fin.ext (hx.trans h19)
      rw [he]
      exact tile19

    by_cases h20 : n = 20
    · have he : x = (20 : Col) := Fin.ext (hx.trans h20)
      rw [he]
      exact tile20

    by_cases h21 : n = 21
    · have he : x = (21 : Col) := Fin.ext (hx.trans h21)
      rw [he]
      exact tile21

    by_cases h22 : n = 22
    · have he : x = (22 : Col) := Fin.ext (hx.trans h22)
      rw [he]
      exact tile22

    by_cases h23 : n = 23
    · have he : x = (23 : Col) := Fin.ext (hx.trans h23)
      rw [he]
      exact tile23

    by_cases h24 : n = 24
    · have he : x = (24 : Col) := Fin.ext (hx.trans h24)
      rw [he]
      exact tile24

    by_cases h25 : n = 25
    · have he : x = (25 : Col) := Fin.ext (hx.trans h25)
      rw [he]
      exact tile25

    by_cases h26 : n = 26
    · have he : x = (26 : Col) := Fin.ext (hx.trans h26)
      rw [he]
      exact tile26

    omega
  have hb := table b.val b.isLt b rfl
  have hc := (List.all_eq_true.mp hb) c (by simp)
  simpa using (List.all_eq_true.mp hc) d (by simp)

theorem isTile_iff (a b c d : Col) : isTile a b c d = true ↔ test a b c d = true := by
  simp [isTile,predecessors_eq]
end A186564.Local

/- Assign a class to a seven-column word by its base-27 encoding. The default is class zero. -/
namespace A186564.Local
private def tagPart0 (k : Nat) : Fin 32 :=
  (if k < 6 then (if k < 3 then (if k = 0 then 31 else 0) else (if k = 3 then 23 else 0)) else (if k < 9 then (if k = 6 then 23 else 0) else (if k = 9 then 25 else 0)))

private def tagPart1 (k : Nat) : Fin 32 :=
  (if k < 15 then (if k < 13 then (if k = 12 then 23 else 0) else (if k = 13 then 22 else 0)) else (if k < 18 then (if k = 15 then 23 else 0) else (if k < 21 then (if k = 18 then 25 else 0) else (if k = 21 then 23 else 0))))

private def tagPart2 (k : Nat) : Fin 32 :=
  (if k < 243 then (if k < 26 then (if k = 24 then 23 else 0) else (if k = 26 then 22 else 0)) else (if k < 246 then (if k = 243 then 30 else 0) else (if k = 246 then 23 else 0)))

private def tagPart3 (k : Nat) : Fin 32 :=
  (if k < 255 then (if k < 252 then (if k = 249 then 23 else 0) else (if k = 252 then 25 else 0)) else (if k < 258 then (if k = 255 then 23 else 0) else (if k < 261 then (if k = 258 then 23 else 0) else (if k = 261 then 25 else 0))))

private def tagPart4 (k : Nat) : Fin 32 :=
  (if k < 486 then (if k < 267 then (if k = 264 then 23 else 0) else (if k = 267 then 23 else 0)) else (if k < 489 then (if k = 486 then 30 else 0) else (if k = 489 then 23 else 0)))

private def tagPart5 (k : Nat) : Fin 32 :=
  (if k < 498 then (if k < 495 then (if k = 492 then 23 else 0) else (if k = 495 then 25 else 0)) else (if k < 501 then (if k = 498 then 23 else 0) else (if k < 504 then (if k = 501 then 23 else 0) else (if k = 504 then 25 else 0))))

private def tagPart6 (k : Nat) : Fin 32 :=
  (if k < 6643 then (if k < 510 then (if k = 507 then 23 else 0) else (if k = 510 then 23 else 0)) else (if k < 6652 then (if k = 6643 then 21 else 0) else (if k = 6652 then 21 else 0)))

private def tagPart7 (k : Nat) : Fin 32 :=
  (if k < 6898 then (if k < 6889 then (if k = 6661 then 21 else 0) else (if k = 6889 then 21 else 0)) else (if k < 6907 then (if k = 6898 then 21 else 0) else (if k < 7135 then (if k = 6907 then 21 else 0) else (if k = 7135 then 21 else 0))))

private def tagPart8 (k : Nat) : Fin 32 :=
  (if k < 13286 then (if k < 7153 then (if k = 7144 then 21 else 0) else (if k = 7153 then 21 else 0)) else (if k < 13295 then (if k = 13286 then 21 else 0) else (if k = 13295 then 21 else 0)))

private def tagPart9 (k : Nat) : Fin 32 :=
  (if k < 13541 then (if k < 13532 then (if k = 13304 then 21 else 0) else (if k = 13532 then 21 else 0)) else (if k < 13550 then (if k = 13541 then 21 else 0) else (if k < 13778 then (if k = 13550 then 21 else 0) else (if k = 13778 then 21 else 0))))

private def tagPart10 (k : Nat) : Fin 32 :=
  (if k < 179361 then (if k < 13796 then (if k = 13787 then 21 else 0) else (if k = 13796 then 21 else 0)) else (if k < 179370 then (if k = 179361 then 18 else 0) else (if k = 179370 then 18 else 0)))

private def tagPart11 (k : Nat) : Fin 32 :=
  (if k < 358731 then (if k < 358722 then (if k = 179379 then 18 else 0) else (if k = 358722 then 18 else 0)) else (if k < 358740 then (if k = 358731 then 18 else 0) else (if k < 4842747 then (if k = 358740 then 18 else 0) else (if k = 4842747 then 8 else 0))))

private def tagPart12 (k : Nat) : Fin 32 :=
  (if k < 9685494 then (if k < 4843239 then (if k = 4842993 then 8 else 0) else (if k = 4843239 then 8 else 0)) else (if k < 9685740 then (if k = 9685494 then 8 else 0) else (if k = 9685740 then 8 else 0)))

private def tagPart13 (k : Nat) : Fin 32 :=
  (if k < 130760812 then (if k < 130754169 then (if k = 9685986 then 8 else 0) else (if k = 130754169 then 5 else 0)) else (if k < 130767455 then (if k = 130760812 then 5 else 0) else (if k < 261508338 then (if k = 130767455 then 5 else 0) else (if k = 261508338 then 5 else 0))))

private def tagPart14 (k : Nat) : Fin 32 :=
  (if k < 387420489 then (if k < 261521624 then (if k = 261514981 then 5 else 0) else (if k = 261521624 then 5 else 0)) else (if k < 387420492 then (if k = 387420489 then 29 else 0) else (if k < 387420495 then (if k = 387420492 then 19 else 0) else (if k = 387420495 then 19 else 0))))

private def tagPart15 (k : Nat) : Fin 32 :=
  (if k < 387420502 then (if k < 387420501 then (if k = 387420498 then 24 else 0) else (if k = 387420501 then 19 else 0)) else (if k < 387420504 then (if k = 387420502 then 20 else 0) else (if k < 387420507 then (if k = 387420504 then 19 else 0) else (if k = 387420507 then 24 else 0))))

private def tagPart16 (k : Nat) : Fin 32 :=
  (if k < 387420515 then (if k < 387420513 then (if k = 387420510 then 19 else 0) else (if k = 387420513 then 19 else 0)) else (if k < 387420732 then (if k = 387420515 then 20 else 0) else (if k = 387420732 then 29 else 0)))

private def tagPart17 (k : Nat) : Fin 32 :=
  (if k < 387420741 then (if k < 387420738 then (if k = 387420735 then 19 else 0) else (if k = 387420738 then 19 else 0)) else (if k < 387420744 then (if k = 387420741 then 24 else 0) else (if k < 387420747 then (if k = 387420744 then 19 else 0) else (if k = 387420747 then 19 else 0))))

private def tagPart18 (k : Nat) : Fin 32 :=
  (if k < 387420756 then (if k < 387420753 then (if k = 387420750 then 24 else 0) else (if k = 387420753 then 19 else 0)) else (if k < 387420975 then (if k = 387420756 then 19 else 0) else (if k = 387420975 then 29 else 0)))

private def tagPart19 (k : Nat) : Fin 32 :=
  (if k < 387420984 then (if k < 387420981 then (if k = 387420978 then 19 else 0) else (if k = 387420981 then 19 else 0)) else (if k < 387420987 then (if k = 387420984 then 24 else 0) else (if k < 387420990 then (if k = 387420987 then 19 else 0) else (if k = 387420990 then 19 else 0))))

private def tagPart20 (k : Nat) : Fin 32 :=
  (if k < 387420999 then (if k < 387420996 then (if k = 387420993 then 24 else 0) else (if k = 387420996 then 19 else 0)) else (if k < 387427132 then (if k = 387420999 then 19 else 0) else (if k = 387427132 then 19 else 0)))

private def tagPart21 (k : Nat) : Fin 32 :=
  (if k < 387427378 then (if k < 387427150 then (if k = 387427141 then 19 else 0) else (if k = 387427150 then 19 else 0)) else (if k < 387427387 then (if k = 387427378 then 19 else 0) else (if k < 387427396 then (if k = 387427387 then 19 else 0) else (if k = 387427396 then 19 else 0))))

private def tagPart22 (k : Nat) : Fin 32 :=
  (if k < 387427642 then (if k < 387427633 then (if k = 387427624 then 19 else 0) else (if k = 387427633 then 19 else 0)) else (if k < 387433775 then (if k = 387427642 then 19 else 0) else (if k = 387433775 then 19 else 0)))

private def tagPart23 (k : Nat) : Fin 32 :=
  (if k < 387434021 then (if k < 387433793 then (if k = 387433784 then 19 else 0) else (if k = 387433793 then 19 else 0)) else (if k < 387434030 then (if k = 387434021 then 19 else 0) else (if k < 387434039 then (if k = 387434030 then 19 else 0) else (if k = 387434039 then 19 else 0))))

private def tagPart24 (k : Nat) : Fin 32 :=
  (if k < 387434285 then (if k < 387434276 then (if k = 387434267 then 19 else 0) else (if k = 387434276 then 19 else 0)) else (if k < 518174658 then (if k = 387434285 then 19 else 0) else (if k = 518174658 then 4 else 0)))

private def tagPart25 (k : Nat) : Fin 32 :=
  (if k < 648928827 then (if k < 518187944 then (if k = 518181301 then 4 else 0) else (if k = 518187944 then 4 else 0)) else (if k < 648935470 then (if k = 648928827 then 4 else 0) else (if k < 648942113 then (if k = 648935470 then 4 else 0) else (if k = 648942113 then 4 else 0))))

private def tagPart26 (k : Nat) : Fin 32 :=
  (if k < 774840984 then (if k < 774840981 then (if k = 774840978 then 29 else 0) else (if k = 774840981 then 19 else 0)) else (if k < 774840987 then (if k = 774840984 then 19 else 0) else (if k = 774840987 then 24 else 0)))

private def tagPart27 (k : Nat) : Fin 32 :=
  (if k < 774840993 then (if k < 774840991 then (if k = 774840990 then 19 else 0) else (if k = 774840991 then 20 else 0)) else (if k < 774840996 then (if k = 774840993 then 19 else 0) else (if k < 774840999 then (if k = 774840996 then 24 else 0) else (if k = 774840999 then 19 else 0))))

private def tagPart28 (k : Nat) : Fin 32 :=
  (if k < 774841221 then (if k < 774841004 then (if k = 774841002 then 19 else 0) else (if k = 774841004 then 20 else 0)) else (if k < 774841224 then (if k = 774841221 then 29 else 0) else (if k = 774841224 then 19 else 0)))

private def tagPart29 (k : Nat) : Fin 32 :=
  (if k < 774841233 then (if k < 774841230 then (if k = 774841227 then 19 else 0) else (if k = 774841230 then 24 else 0)) else (if k < 774841236 then (if k = 774841233 then 19 else 0) else (if k < 774841239 then (if k = 774841236 then 19 else 0) else (if k = 774841239 then 24 else 0))))

private def tagPart30 (k : Nat) : Fin 32 :=
  (if k < 774841464 then (if k < 774841245 then (if k = 774841242 then 19 else 0) else (if k = 774841245 then 19 else 0)) else (if k < 774841467 then (if k = 774841464 then 29 else 0) else (if k < 774841470 then (if k = 774841467 then 19 else 0) else (if k = 774841470 then 19 else 0))))

private def tagPart31 (k : Nat) : Fin 32 :=
  (if k < 774841479 then (if k < 774841476 then (if k = 774841473 then 24 else 0) else (if k = 774841476 then 19 else 0)) else (if k < 774841482 then (if k = 774841479 then 19 else 0) else (if k < 774841485 then (if k = 774841482 then 24 else 0) else (if k = 774841485 then 19 else 0))))

private def tagPart32 (k : Nat) : Fin 32 :=
  (if k < 774847630 then (if k < 774847621 then (if k = 774841488 then 19 else 0) else (if k = 774847621 then 19 else 0)) else (if k < 774847639 then (if k = 774847630 then 19 else 0) else (if k = 774847639 then 19 else 0)))

private def tagPart33 (k : Nat) : Fin 32 :=
  (if k < 774847885 then (if k < 774847876 then (if k = 774847867 then 19 else 0) else (if k = 774847876 then 19 else 0)) else (if k < 774848113 then (if k = 774847885 then 19 else 0) else (if k < 774848122 then (if k = 774848113 then 19 else 0) else (if k = 774848122 then 19 else 0))))

private def tagPart34 (k : Nat) : Fin 32 :=
  (if k < 774854273 then (if k < 774854264 then (if k = 774848131 then 19 else 0) else (if k = 774854264 then 19 else 0)) else (if k < 774854282 then (if k = 774854273 then 19 else 0) else (if k = 774854282 then 19 else 0)))

private def tagPart35 (k : Nat) : Fin 32 :=
  (if k < 774854528 then (if k < 774854519 then (if k = 774854510 then 19 else 0) else (if k = 774854519 then 19 else 0)) else (if k < 774854756 then (if k = 774854528 then 19 else 0) else (if k < 774854765 then (if k = 774854756 then 19 else 0) else (if k = 774854765 then 19 else 0))))

private def tagPart36 (k : Nat) : Fin 32 :=
  (if k < 905601790 then (if k < 905595147 then (if k = 774854774 then 19 else 0) else (if k = 905595147 then 4 else 0)) else (if k < 905608433 then (if k = 905601790 then 4 else 0) else (if k = 905608433 then 4 else 0)))

private def tagPart37 (k : Nat) : Fin 32 :=
  (if k < 1036362602 then (if k < 1036355959 then (if k = 1036349316 then 4 else 0) else (if k = 1036355959 then 4 else 0)) else (if k < 1176610374 then (if k = 1036362602 then 4 else 0) else (if k < 1176610377 then (if k = 1176610374 then 26 else 0) else (if k = 1176610377 then 11 else 0))))

private def tagPart38 (k : Nat) : Fin 32 :=
  (if k < 1176610386 then (if k < 1176610383 then (if k = 1176610380 then 11 else 0) else (if k = 1176610383 then 11 else 0)) else (if k < 1176610387 then (if k = 1176610386 then 11 else 0) else (if k = 1176610387 then 16 else 0)))

private def tagPart39 (k : Nat) : Fin 32 :=
  (if k < 1176610395 then (if k < 1176610392 then (if k = 1176610389 then 11 else 0) else (if k = 1176610392 then 11 else 0)) else (if k < 1176610398 then (if k = 1176610395 then 11 else 0) else (if k < 1176610400 then (if k = 1176610398 then 11 else 0) else (if k = 1176610400 then 16 else 0))))

private def tagPart40 (k : Nat) : Fin 32 :=
  (if k < 1176610623 then (if k < 1176610620 then (if k = 1176610617 then 26 else 0) else (if k = 1176610620 then 11 else 0)) else (if k < 1176610626 then (if k = 1176610623 then 11 else 0) else (if k = 1176610626 then 11 else 0)))

private def tagPart41 (k : Nat) : Fin 32 :=
  (if k < 1176610635 then (if k < 1176610632 then (if k = 1176610629 then 11 else 0) else (if k = 1176610632 then 11 else 0)) else (if k < 1176610638 then (if k = 1176610635 then 11 else 0) else (if k < 1176610641 then (if k = 1176610638 then 11 else 0) else (if k = 1176610641 then 11 else 0))))

private def tagPart42 (k : Nat) : Fin 32 :=
  (if k < 1176610866 then (if k < 1176610863 then (if k = 1176610860 then 26 else 0) else (if k = 1176610863 then 11 else 0)) else (if k < 1176610869 then (if k = 1176610866 then 11 else 0) else (if k = 1176610869 then 11 else 0)))

private def tagPart43 (k : Nat) : Fin 32 :=
  (if k < 1176610878 then (if k < 1176610875 then (if k = 1176610872 then 11 else 0) else (if k = 1176610875 then 11 else 0)) else (if k < 1176610881 then (if k = 1176610878 then 11 else 0) else (if k < 1176610884 then (if k = 1176610881 then 11 else 0) else (if k = 1176610884 then 11 else 0))))

private def tagPart44 (k : Nat) : Fin 32 :=
  (if k < 1181453613 then (if k < 1181453367 then (if k = 1181453121 then 7 else 0) else (if k = 1181453367 then 7 else 0)) else (if k < 1186295868 then (if k = 1181453613 then 7 else 0) else (if k = 1186295868 then 7 else 0)))

private def tagPart45 (k : Nat) : Fin 32 :=
  (if k < 1564030863 then (if k < 1186296360 then (if k = 1186296114 then 7 else 0) else (if k = 1186296360 then 7 else 0)) else (if k < 1564030866 then (if k = 1564030863 then 28 else 0) else (if k < 1564030869 then (if k = 1564030866 then 16 else 0) else (if k = 1564030869 then 16 else 0))))

private def tagPart46 (k : Nat) : Fin 32 :=
  (if k < 1564030876 then (if k < 1564030875 then (if k = 1564030872 then 16 else 0) else (if k = 1564030875 then 16 else 0)) else (if k < 1564030878 then (if k = 1564030876 then 16 else 0) else (if k < 1564030881 then (if k = 1564030878 then 16 else 0) else (if k = 1564030881 then 16 else 0))))

private def tagPart47 (k : Nat) : Fin 32 :=
  (if k < 1564030889 then (if k < 1564030887 then (if k = 1564030884 then 16 else 0) else (if k = 1564030887 then 16 else 0)) else (if k < 1564031106 then (if k = 1564030889 then 16 else 0) else (if k < 1564031109 then (if k = 1564031106 then 28 else 0) else (if k = 1564031109 then 16 else 0))))

private def tagPart48 (k : Nat) : Fin 32 :=
  (if k < 1564031118 then (if k < 1564031115 then (if k = 1564031112 then 16 else 0) else (if k = 1564031115 then 16 else 0)) else (if k < 1564031121 then (if k = 1564031118 then 16 else 0) else (if k = 1564031121 then 16 else 0)))

private def tagPart49 (k : Nat) : Fin 32 :=
  (if k < 1564031130 then (if k < 1564031127 then (if k = 1564031124 then 16 else 0) else (if k = 1564031127 then 16 else 0)) else (if k < 1564031349 then (if k = 1564031130 then 16 else 0) else (if k < 1564031352 then (if k = 1564031349 then 28 else 0) else (if k = 1564031352 then 16 else 0))))

private def tagPart50 (k : Nat) : Fin 32 :=
  (if k < 1564031361 then (if k < 1564031358 then (if k = 1564031355 then 16 else 0) else (if k = 1564031358 then 16 else 0)) else (if k < 1564031364 then (if k = 1564031361 then 16 else 0) else (if k = 1564031364 then 16 else 0)))

private def tagPart51 (k : Nat) : Fin 32 :=
  (if k < 1564031373 then (if k < 1564031370 then (if k = 1564031367 then 16 else 0) else (if k = 1564031370 then 16 else 0)) else (if k < 1699634668 then (if k = 1564031373 then 16 else 0) else (if k < 1951451352 then (if k = 1699634668 then 1 else 0) else (if k = 1951451352 then 28 else 0))))

private def tagPart52 (k : Nat) : Fin 32 :=
  (if k < 1951451361 then (if k < 1951451358 then (if k = 1951451355 then 16 else 0) else (if k = 1951451358 then 16 else 0)) else (if k < 1951451364 then (if k = 1951451361 then 16 else 0) else (if k = 1951451364 then 16 else 0)))

private def tagPart53 (k : Nat) : Fin 32 :=
  (if k < 1951451370 then (if k < 1951451367 then (if k = 1951451365 then 16 else 0) else (if k = 1951451367 then 16 else 0)) else (if k < 1951451373 then (if k = 1951451370 then 16 else 0) else (if k < 1951451376 then (if k = 1951451373 then 16 else 0) else (if k = 1951451376 then 16 else 0))))

private def tagPart54 (k : Nat) : Fin 32 :=
  (if k < 1951451598 then (if k < 1951451595 then (if k = 1951451378 then 16 else 0) else (if k = 1951451595 then 28 else 0)) else (if k < 1951451601 then (if k = 1951451598 then 16 else 0) else (if k = 1951451601 then 16 else 0)))

private def tagPart55 (k : Nat) : Fin 32 :=
  (if k < 1951451610 then (if k < 1951451607 then (if k = 1951451604 then 16 else 0) else (if k = 1951451607 then 16 else 0)) else (if k < 1951451613 then (if k = 1951451610 then 16 else 0) else (if k < 1951451616 then (if k = 1951451613 then 16 else 0) else (if k = 1951451616 then 16 else 0))))

private def tagPart56 (k : Nat) : Fin 32 :=
  (if k < 1951451841 then (if k < 1951451838 then (if k = 1951451619 then 16 else 0) else (if k = 1951451838 then 28 else 0)) else (if k < 1951451844 then (if k = 1951451841 then 16 else 0) else (if k = 1951451844 then 16 else 0)))

private def tagPart57 (k : Nat) : Fin 32 :=
  (if k < 1951451853 then (if k < 1951451850 then (if k = 1951451847 then 16 else 0) else (if k = 1951451850 then 16 else 0)) else (if k < 1951451856 then (if k = 1951451853 then 16 else 0) else (if k < 1951451859 then (if k = 1951451856 then 16 else 0) else (if k = 1951451859 then 16 else 0))))

private def tagPart58 (k : Nat) : Fin 32 :=
  (if k < 2353220748 then (if k < 2217815969 then (if k = 1951451862 then 16 else 0) else (if k = 2217815969 then 1 else 0)) else (if k < 2353220751 then (if k = 2353220748 then 26 else 0) else (if k = 2353220751 then 11 else 0)))

private def tagPart59 (k : Nat) : Fin 32 :=
  (if k < 2353220760 then (if k < 2353220757 then (if k = 2353220754 then 11 else 0) else (if k = 2353220757 then 11 else 0)) else (if k < 2353220761 then (if k = 2353220760 then 11 else 0) else (if k < 2353220763 then (if k = 2353220761 then 16 else 0) else (if k = 2353220763 then 11 else 0))))

private def tagPart60 (k : Nat) : Fin 32 :=
  (if k < 2353220772 then (if k < 2353220769 then (if k = 2353220766 then 11 else 0) else (if k = 2353220769 then 11 else 0)) else (if k < 2353220774 then (if k = 2353220772 then 11 else 0) else (if k = 2353220774 then 16 else 0)))

private def tagPart61 (k : Nat) : Fin 32 :=
  (if k < 2353220997 then (if k < 2353220994 then (if k = 2353220991 then 26 else 0) else (if k = 2353220994 then 11 else 0)) else (if k < 2353221000 then (if k = 2353220997 then 11 else 0) else (if k < 2353221003 then (if k = 2353221000 then 11 else 0) else (if k = 2353221003 then 11 else 0))))

private def tagPart62 (k : Nat) : Fin 32 :=
  (if k < 2353221012 then (if k < 2353221009 then (if k = 2353221006 then 11 else 0) else (if k = 2353221009 then 11 else 0)) else (if k < 2353221015 then (if k = 2353221012 then 11 else 0) else (if k < 2353221234 then (if k = 2353221015 then 11 else 0) else (if k = 2353221234 then 26 else 0))))

private def tagPart63 (k : Nat) : Fin 32 :=
  (if k < 2353221243 then (if k < 2353221240 then (if k = 2353221237 then 11 else 0) else (if k = 2353221240 then 11 else 0)) else (if k < 2353221246 then (if k = 2353221243 then 11 else 0) else (if k < 2353221249 then (if k = 2353221246 then 11 else 0) else (if k = 2353221249 then 11 else 0))))

private def tagPart64 (k : Nat) : Fin 32 :=
  (if k < 2353221258 then (if k < 2353221255 then (if k = 2353221252 then 11 else 0) else (if k = 2353221255 then 11 else 0)) else (if k < 2358063495 then (if k = 2353221258 then 11 else 0) else (if k = 2358063495 then 7 else 0)))

private def tagPart65 (k : Nat) : Fin 32 :=
  (if k < 2362906242 then (if k < 2358063987 then (if k = 2358063741 then 7 else 0) else (if k = 2358063987 then 7 else 0)) else (if k < 2362906488 then (if k = 2362906242 then 7 else 0) else (if k < 2362906734 then (if k = 2362906488 then 7 else 0) else (if k = 2362906734 then 7 else 0))))

private def tagPart66 (k : Nat) : Fin 32 :=
  (if k < 2740641243 then (if k < 2740641240 then (if k = 2740641237 then 28 else 0) else (if k = 2740641240 then 16 else 0)) else (if k < 2740641246 then (if k = 2740641243 then 16 else 0) else (if k = 2740641246 then 16 else 0)))

private def tagPart67 (k : Nat) : Fin 32 :=
  (if k < 2740641252 then (if k < 2740641250 then (if k = 2740641249 then 16 else 0) else (if k = 2740641250 then 16 else 0)) else (if k < 2740641255 then (if k = 2740641252 then 16 else 0) else (if k < 2740641258 then (if k = 2740641255 then 16 else 0) else (if k = 2740641258 then 16 else 0))))

private def tagPart68 (k : Nat) : Fin 32 :=
  (if k < 2740641480 then (if k < 2740641263 then (if k = 2740641261 then 16 else 0) else (if k = 2740641263 then 16 else 0)) else (if k < 2740641483 then (if k = 2740641480 then 28 else 0) else (if k = 2740641483 then 16 else 0)))

private def tagPart69 (k : Nat) : Fin 32 :=
  (if k < 2740641492 then (if k < 2740641489 then (if k = 2740641486 then 16 else 0) else (if k = 2740641489 then 16 else 0)) else (if k < 2740641495 then (if k = 2740641492 then 16 else 0) else (if k < 2740641498 then (if k = 2740641495 then 16 else 0) else (if k = 2740641498 then 16 else 0))))

private def tagPart70 (k : Nat) : Fin 32 :=
  (if k < 2740641723 then (if k < 2740641504 then (if k = 2740641501 then 16 else 0) else (if k = 2740641504 then 16 else 0)) else (if k < 2740641726 then (if k = 2740641723 then 28 else 0) else (if k = 2740641726 then 16 else 0)))

private def tagPart71 (k : Nat) : Fin 32 :=
  (if k < 2740641735 then (if k < 2740641732 then (if k = 2740641729 then 16 else 0) else (if k = 2740641732 then 16 else 0)) else (if k < 2740641738 then (if k = 2740641735 then 16 else 0) else (if k < 2740641741 then (if k = 2740641738 then 16 else 0) else (if k = 2740641741 then 16 else 0))))

private def tagPart72 (k : Nat) : Fin 32 :=
  (if k < 2881088035 then (if k < 2740641747 then (if k = 2740641744 then 16 else 0) else (if k = 2740641747 then 16 else 0)) else (if k < 3128061726 then (if k = 2881088035 then 1 else 0) else (if k = 3128061726 then 28 else 0)))

private def tagPart73 (k : Nat) : Fin 32 :=
  (if k < 3128061735 then (if k < 3128061732 then (if k = 3128061729 then 16 else 0) else (if k = 3128061732 then 16 else 0)) else (if k < 3128061738 then (if k = 3128061735 then 16 else 0) else (if k < 3128061739 then (if k = 3128061738 then 16 else 0) else (if k = 3128061739 then 16 else 0))))

private def tagPart74 (k : Nat) : Fin 32 :=
  (if k < 3128061747 then (if k < 3128061744 then (if k = 3128061741 then 16 else 0) else (if k = 3128061744 then 16 else 0)) else (if k < 3128061750 then (if k = 3128061747 then 16 else 0) else (if k = 3128061750 then 16 else 0)))

private def tagPart75 (k : Nat) : Fin 32 :=
  (if k < 3128061972 then (if k < 3128061969 then (if k = 3128061752 then 16 else 0) else (if k = 3128061969 then 28 else 0)) else (if k < 3128061975 then (if k = 3128061972 then 16 else 0) else (if k < 3128061978 then (if k = 3128061975 then 16 else 0) else (if k = 3128061978 then 16 else 0))))

private def tagPart76 (k : Nat) : Fin 32 :=
  (if k < 3128061987 then (if k < 3128061984 then (if k = 3128061981 then 16 else 0) else (if k = 3128061984 then 16 else 0)) else (if k < 3128061990 then (if k = 3128061987 then 16 else 0) else (if k = 3128061990 then 16 else 0)))

private def tagPart77 (k : Nat) : Fin 32 :=
  (if k < 3128062215 then (if k < 3128062212 then (if k = 3128061993 then 16 else 0) else (if k = 3128062212 then 28 else 0)) else (if k < 3128062218 then (if k = 3128062215 then 16 else 0) else (if k < 3128062221 then (if k = 3128062218 then 16 else 0) else (if k = 3128062221 then 16 else 0))))

private def tagPart78 (k : Nat) : Fin 32 :=
  (if k < 3128062230 then (if k < 3128062227 then (if k = 3128062224 then 16 else 0) else (if k = 3128062227 then 16 else 0)) else (if k < 3128062233 then (if k = 3128062230 then 16 else 0) else (if k < 3128062236 then (if k = 3128062233 then 16 else 0) else (if k = 3128062236 then 16 else 0))))

private def tagPart79 (k : Nat) : Fin 32 :=
  (if k < 3486784404 then (if k < 3486784401 then (if k = 3399269336 then 1 else 0) else (if k = 3486784401 then 27 else 0)) else (if k < 3486784407 then (if k = 3486784404 then 14 else 0) else (if k < 3486784410 then (if k = 3486784407 then 14 else 0) else (if k = 3486784410 then 15 else 0))))

private def tagPart80 (k : Nat) : Fin 32 :=
  (if k < 3486784416 then (if k < 3486784414 then (if k = 3486784413 then 14 else 0) else (if k = 3486784414 then 12 else 0)) else (if k < 3486784419 then (if k = 3486784416 then 14 else 0) else (if k = 3486784419 then 15 else 0)))

private def tagPart81 (k : Nat) : Fin 32 :=
  (if k < 3486784427 then (if k < 3486784425 then (if k = 3486784422 then 14 else 0) else (if k = 3486784425 then 14 else 0)) else (if k < 3486784644 then (if k = 3486784427 then 12 else 0) else (if k < 3486784647 then (if k = 3486784644 then 27 else 0) else (if k = 3486784647 then 14 else 0))))

private def tagPart82 (k : Nat) : Fin 32 :=
  (if k < 3486784656 then (if k < 3486784653 then (if k = 3486784650 then 14 else 0) else (if k = 3486784653 then 15 else 0)) else (if k < 3486784659 then (if k = 3486784656 then 14 else 0) else (if k = 3486784659 then 14 else 0)))

private def tagPart83 (k : Nat) : Fin 32 :=
  (if k < 3486784668 then (if k < 3486784665 then (if k = 3486784662 then 15 else 0) else (if k = 3486784665 then 14 else 0)) else (if k < 3486784887 then (if k = 3486784668 then 14 else 0) else (if k < 3486784890 then (if k = 3486784887 then 27 else 0) else (if k = 3486784890 then 14 else 0))))

private def tagPart84 (k : Nat) : Fin 32 :=
  (if k < 3486784899 then (if k < 3486784896 then (if k = 3486784893 then 14 else 0) else (if k = 3486784896 then 15 else 0)) else (if k < 3486784902 then (if k = 3486784899 then 14 else 0) else (if k = 3486784902 then 14 else 0)))

private def tagPart85 (k : Nat) : Fin 32 :=
  (if k < 3486784911 then (if k < 3486784908 then (if k = 3486784905 then 15 else 0) else (if k = 3486784908 then 14 else 0)) else (if k < 3486791044 then (if k = 3486784911 then 14 else 0) else (if k < 3486791053 then (if k = 3486791044 then 13 else 0) else (if k = 3486791053 then 13 else 0))))

private def tagPart86 (k : Nat) : Fin 32 :=
  (if k < 3486791299 then (if k < 3486791290 then (if k = 3486791062 then 13 else 0) else (if k = 3486791290 then 13 else 0)) else (if k < 3486791308 then (if k = 3486791299 then 13 else 0) else (if k = 3486791308 then 13 else 0)))

private def tagPart87 (k : Nat) : Fin 32 :=
  (if k < 3486791554 then (if k < 3486791545 then (if k = 3486791536 then 13 else 0) else (if k = 3486791545 then 13 else 0)) else (if k < 3486797687 then (if k = 3486791554 then 13 else 0) else (if k < 3486797696 then (if k = 3486797687 then 13 else 0) else (if k = 3486797696 then 13 else 0))))

private def tagPart88 (k : Nat) : Fin 32 :=
  (if k < 3486797942 then (if k < 3486797933 then (if k = 3486797705 then 13 else 0) else (if k = 3486797933 then 13 else 0)) else (if k < 3486797951 then (if k = 3486797942 then 13 else 0) else (if k = 3486797951 then 13 else 0)))

private def tagPart89 (k : Nat) : Fin 32 :=
  (if k < 3486798197 then (if k < 3486798188 then (if k = 3486798179 then 13 else 0) else (if k = 3486798188 then 13 else 0)) else (if k < 3530362563 then (if k = 3486798197 then 13 else 0) else (if k < 3530362572 then (if k = 3530362563 then 17 else 0) else (if k = 3530362572 then 17 else 0))))

private def tagPart90 (k : Nat) : Fin 32 :=
  (if k < 3530541933 then (if k < 3530541924 then (if k = 3530362581 then 17 else 0) else (if k = 3530541924 then 17 else 0)) else (if k < 3530541942 then (if k = 3530541933 then 17 else 0) else (if k = 3530541942 then 17 else 0)))

private def tagPart91 (k : Nat) : Fin 32 :=
  (if k < 3530721303 then (if k < 3530721294 then (if k = 3530721285 then 17 else 0) else (if k = 3530721294 then 17 else 0)) else (if k < 3620891493 then (if k = 3530721303 then 17 else 0) else (if k < 4048723234 then (if k = 3620891493 then 9 else 0) else (if k = 4048723234 then 1 else 0))))

private def tagPart92 (k : Nat) : Fin 32 :=
  (if k < 5036466357 then (if k < 4711995300 then (if k = 4566904535 then 1 else 0) else (if k = 4711995300 then 1 else 0)) else (if k < 5036466360 then (if k = 5036466357 then 10 else 0) else (if k = 5036466360 then 3 else 0)))

private def tagPart93 (k : Nat) : Fin 32 :=
  (if k < 5036466369 then (if k < 5036466366 then (if k = 5036466363 then 3 else 0) else (if k = 5036466366 then 6 else 0)) else (if k < 5036466370 then (if k = 5036466369 then 3 else 0) else (if k < 5036466372 then (if k = 5036466370 then 1 else 0) else (if k = 5036466372 then 3 else 0))))

private def tagPart94 (k : Nat) : Fin 32 :=
  (if k < 5036466381 then (if k < 5036466378 then (if k = 5036466375 then 6 else 0) else (if k = 5036466378 then 3 else 0)) else (if k < 5036466383 then (if k = 5036466381 then 3 else 0) else (if k < 5036466600 then (if k = 5036466383 then 1 else 0) else (if k = 5036466600 then 10 else 0))))

private def tagPart95 (k : Nat) : Fin 32 :=
  (if k < 5036466609 then (if k < 5036466606 then (if k = 5036466603 then 3 else 0) else (if k = 5036466606 then 3 else 0)) else (if k < 5036466612 then (if k = 5036466609 then 6 else 0) else (if k < 5036466615 then (if k = 5036466612 then 3 else 0) else (if k = 5036466615 then 3 else 0))))

private def tagPart96 (k : Nat) : Fin 32 :=
  (if k < 5036466624 then (if k < 5036466621 then (if k = 5036466618 then 6 else 0) else (if k = 5036466621 then 3 else 0)) else (if k < 5036466843 then (if k = 5036466624 then 3 else 0) else (if k = 5036466843 then 10 else 0)))

private def tagPart97 (k : Nat) : Fin 32 :=
  (if k < 5036466852 then (if k < 5036466849 then (if k = 5036466846 then 3 else 0) else (if k = 5036466849 then 3 else 0)) else (if k < 5036466855 then (if k = 5036466852 then 6 else 0) else (if k < 5036466858 then (if k = 5036466855 then 3 else 0) else (if k = 5036466858 then 3 else 0))))

private def tagPart98 (k : Nat) : Fin 32 :=
  (if k < 5036466867 then (if k < 5036466864 then (if k = 5036466861 then 6 else 0) else (if k = 5036466864 then 3 else 0)) else (if k < 5036473000 then (if k = 5036466867 then 3 else 0) else (if k = 5036473000 then 2 else 0)))

private def tagPart99 (k : Nat) : Fin 32 :=
  (if k < 5036473246 then (if k < 5036473018 then (if k = 5036473009 then 2 else 0) else (if k = 5036473018 then 2 else 0)) else (if k < 5036473255 then (if k = 5036473246 then 2 else 0) else (if k < 5036473264 then (if k = 5036473255 then 2 else 0) else (if k = 5036473264 then 2 else 0))))

private def tagPart100 (k : Nat) : Fin 32 :=
  (if k < 5036473510 then (if k < 5036473501 then (if k = 5036473492 then 2 else 0) else (if k = 5036473501 then 2 else 0)) else (if k < 5036479643 then (if k = 5036473510 then 2 else 0) else (if k = 5036479643 then 2 else 0)))

private def tagPart101 (k : Nat) : Fin 32 :=
  (if k < 5036479889 then (if k < 5036479661 then (if k = 5036479652 then 2 else 0) else (if k = 5036479661 then 2 else 0)) else (if k < 5036479898 then (if k = 5036479889 then 2 else 0) else (if k < 5036479907 then (if k = 5036479898 then 2 else 0) else (if k = 5036479907 then 2 else 0))))

private def tagPart102 (k : Nat) : Fin 32 :=
  (if k < 5036480153 then (if k < 5036480144 then (if k = 5036480135 then 2 else 0) else (if k = 5036480144 then 2 else 0)) else (if k < 5230176601 then (if k = 5036480153 then 2 else 0) else (if k = 5230176601 then 1 else 0)))

private def tagPart103 (k : Nat) : Fin 32 :=
  (if k < 6411629968 then (if k < 5893448667 then (if k = 5748357902 then 1 else 0) else (if k = 5893448667 then 1 else 0)) else (if k < 6929811269 then (if k = 6411629968 then 1 else 0) else (if k < 6973568802 then (if k = 6929811269 then 1 else 0) else (if k = 6973568802 then 27 else 0))))

private def tagPart104 (k : Nat) : Fin 32 :=
  (if k < 6973568811 then (if k < 6973568808 then (if k = 6973568805 then 14 else 0) else (if k = 6973568808 then 14 else 0)) else (if k < 6973568814 then (if k = 6973568811 then 15 else 0) else (if k = 6973568814 then 14 else 0)))

private def tagPart105 (k : Nat) : Fin 32 :=
  (if k < 6973568820 then (if k < 6973568817 then (if k = 6973568815 then 12 else 0) else (if k = 6973568817 then 14 else 0)) else (if k < 6973568823 then (if k = 6973568820 then 15 else 0) else (if k < 6973568826 then (if k = 6973568823 then 14 else 0) else (if k = 6973568826 then 14 else 0))))

private def tagPart106 (k : Nat) : Fin 32 :=
  (if k < 6973569048 then (if k < 6973569045 then (if k = 6973568828 then 12 else 0) else (if k = 6973569045 then 27 else 0)) else (if k < 6973569051 then (if k = 6973569048 then 14 else 0) else (if k = 6973569051 then 14 else 0)))

private def tagPart107 (k : Nat) : Fin 32 :=
  (if k < 6973569060 then (if k < 6973569057 then (if k = 6973569054 then 15 else 0) else (if k = 6973569057 then 14 else 0)) else (if k < 6973569063 then (if k = 6973569060 then 14 else 0) else (if k < 6973569066 then (if k = 6973569063 then 15 else 0) else (if k = 6973569066 then 14 else 0))))

private def tagPart108 (k : Nat) : Fin 32 :=
  (if k < 6973569291 then (if k < 6973569288 then (if k = 6973569069 then 14 else 0) else (if k = 6973569288 then 27 else 0)) else (if k < 6973569294 then (if k = 6973569291 then 14 else 0) else (if k = 6973569294 then 14 else 0)))

private def tagPart109 (k : Nat) : Fin 32 :=
  (if k < 6973569303 then (if k < 6973569300 then (if k = 6973569297 then 15 else 0) else (if k = 6973569300 then 14 else 0)) else (if k < 6973569306 then (if k = 6973569303 then 14 else 0) else (if k < 6973569309 then (if k = 6973569306 then 15 else 0) else (if k = 6973569309 then 14 else 0))))

private def tagPart110 (k : Nat) : Fin 32 :=
  (if k < 6973575454 then (if k < 6973575445 then (if k = 6973569312 then 14 else 0) else (if k = 6973575445 then 13 else 0)) else (if k < 6973575463 then (if k = 6973575454 then 13 else 0) else (if k < 6973575691 then (if k = 6973575463 then 13 else 0) else (if k = 6973575691 then 13 else 0))))

private def tagPart111 (k : Nat) : Fin 32 :=
  (if k < 6973575937 then (if k < 6973575709 then (if k = 6973575700 then 13 else 0) else (if k = 6973575709 then 13 else 0)) else (if k < 6973575946 then (if k = 6973575937 then 13 else 0) else (if k < 6973575955 then (if k = 6973575946 then 13 else 0) else (if k = 6973575955 then 13 else 0))))

private def tagPart112 (k : Nat) : Fin 32 :=
  (if k < 6973582106 then (if k < 6973582097 then (if k = 6973582088 then 13 else 0) else (if k = 6973582097 then 13 else 0)) else (if k < 6973582334 then (if k = 6973582106 then 13 else 0) else (if k = 6973582334 then 13 else 0)))

private def tagPart113 (k : Nat) : Fin 32 :=
  (if k < 6973582580 then (if k < 6973582352 then (if k = 6973582343 then 13 else 0) else (if k = 6973582352 then 13 else 0)) else (if k < 6973582589 then (if k = 6973582580 then 13 else 0) else (if k < 6973582598 then (if k = 6973582589 then 13 else 0) else (if k = 6973582598 then 13 else 0))))

private def tagPart114 (k : Nat) : Fin 32 :=
  (if k < 7060725144 then (if k < 7060725135 then (if k = 7060725126 then 17 else 0) else (if k = 7060725135 then 17 else 0)) else (if k < 7060904487 then (if k = 7060725144 then 17 else 0) else (if k = 7060904487 then 17 else 0)))

private def tagPart115 (k : Nat) : Fin 32 :=
  (if k < 7061083848 then (if k < 7060904505 then (if k = 7060904496 then 17 else 0) else (if k = 7060904505 then 17 else 0)) else (if k < 7061083857 then (if k = 7061083848 then 17 else 0) else (if k < 7061083866 then (if k = 7061083857 then 17 else 0) else (if k = 7061083866 then 17 else 0))))

private def tagPart116 (k : Nat) : Fin 32 :=
  (if k < 8097446468 then (if k < 7579265167 then (if k = 7241782986 then 9 else 0) else (if k = 7579265167 then 1 else 0)) else (if k < 8242537233 then (if k = 8097446468 then 1 else 0) else (if k = 8242537233 then 1 else 0)))

private def tagPart117 (k : Nat) : Fin 32 :=
  (if k < 9423990600 then (if k < 9278899835 then (if k = 8760718534 then 1 else 0) else (if k = 9278899835 then 1 else 0)) else (if k < 9942171901 then (if k = 9423990600 then 1 else 0) else (if k < 10072932714 then (if k = 9942171901 then 1 else 0) else (if k = 10072932714 then 10 else 0))))

private def tagPart118 (k : Nat) : Fin 32 :=
  (if k < 10072932723 then (if k < 10072932720 then (if k = 10072932717 then 3 else 0) else (if k = 10072932720 then 3 else 0)) else (if k < 10072932726 then (if k = 10072932723 then 6 else 0) else (if k < 10072932727 then (if k = 10072932726 then 3 else 0) else (if k = 10072932727 then 1 else 0))))

private def tagPart119 (k : Nat) : Fin 32 :=
  (if k < 10072932735 then (if k < 10072932732 then (if k = 10072932729 then 3 else 0) else (if k = 10072932732 then 6 else 0)) else (if k < 10072932738 then (if k = 10072932735 then 3 else 0) else (if k < 10072932740 then (if k = 10072932738 then 3 else 0) else (if k = 10072932740 then 1 else 0))))

private def tagPart120 (k : Nat) : Fin 32 :=
  (if k < 10072932963 then (if k < 10072932960 then (if k = 10072932957 then 10 else 0) else (if k = 10072932960 then 3 else 0)) else (if k < 10072932966 then (if k = 10072932963 then 3 else 0) else (if k = 10072932966 then 6 else 0)))

private def tagPart121 (k : Nat) : Fin 32 :=
  (if k < 10072932975 then (if k < 10072932972 then (if k = 10072932969 then 3 else 0) else (if k = 10072932972 then 3 else 0)) else (if k < 10072932978 then (if k = 10072932975 then 6 else 0) else (if k < 10072932981 then (if k = 10072932978 then 3 else 0) else (if k = 10072932981 then 3 else 0))))

private def tagPart122 (k : Nat) : Fin 32 :=
  (if k < 10072933206 then (if k < 10072933203 then (if k = 10072933200 then 10 else 0) else (if k = 10072933203 then 3 else 0)) else (if k < 10072933209 then (if k = 10072933206 then 3 else 0) else (if k = 10072933209 then 6 else 0)))

private def tagPart123 (k : Nat) : Fin 32 :=
  (if k < 10072933218 then (if k < 10072933215 then (if k = 10072933212 then 3 else 0) else (if k = 10072933215 then 3 else 0)) else (if k < 10072933221 then (if k = 10072933218 then 6 else 0) else (if k < 10072933224 then (if k = 10072933221 then 3 else 0) else (if k = 10072933224 then 3 else 0))))

private def tagPart124 (k : Nat) : Fin 32 :=
  (if k < 10072939375 then (if k < 10072939366 then (if k = 10072939357 then 2 else 0) else (if k = 10072939366 then 2 else 0)) else (if k < 10072939603 then (if k = 10072939375 then 2 else 0) else (if k = 10072939603 then 2 else 0)))

private def tagPart125 (k : Nat) : Fin 32 :=
  (if k < 10072939849 then (if k < 10072939621 then (if k = 10072939612 then 2 else 0) else (if k = 10072939621 then 2 else 0)) else (if k < 10072939858 then (if k = 10072939849 then 2 else 0) else (if k < 10072939867 then (if k = 10072939858 then 2 else 0) else (if k = 10072939867 then 2 else 0))))

private def tagPart126 (k : Nat) : Fin 32 :=
  (if k < 10072946018 then (if k < 10072946009 then (if k = 10072946000 then 2 else 0) else (if k = 10072946009 then 2 else 0)) else (if k < 10072946246 then (if k = 10072946018 then 2 else 0) else (if k < 10072946255 then (if k = 10072946246 then 2 else 0) else (if k = 10072946255 then 2 else 0))))

private def tagPart127 (k : Nat) : Fin 32 :=
  (if k < 10072946501 then (if k < 10072946492 then (if k = 10072946264 then 2 else 0) else (if k = 10072946492 then 2 else 0)) else (if k < 10072946510 then (if k = 10072946501 then 2 else 0) else (if k < 10460353202 then (if k = 10072946510 then 2 else 0) else (if k = 10460353202 then 1 else 0))))

def tag (k : Nat) : Fin 32 :=
  (if k < 2353221252 then (if k < 774841488 then (if k < 387420510 then (if k < 7144 then (if k < 264 then (if k < 24 then (if k < 12 then tagPart0 k else tagPart1 k) else (if k < 249 then tagPart2 k else tagPart3 k)) else (if k < 507 then (if k < 492 then tagPart4 k else tagPart5 k) else (if k < 6661 then tagPart6 k else tagPart7 k))) else (if k < 4842993 then (if k < 13787 then (if k < 13304 then tagPart8 k else tagPart9 k) else (if k < 179379 then tagPart10 k else tagPart11 k)) else (if k < 261514981 then (if k < 9685986 then tagPart12 k else tagPart13 k) else (if k < 387420498 then tagPart14 k else tagPart15 k)))) else (if k < 387434267 then (if k < 387420993 then (if k < 387420750 then (if k < 387420735 then tagPart16 k else tagPart17 k) else (if k < 387420978 then tagPart18 k else tagPart19 k)) else (if k < 387427624 then (if k < 387427141 then tagPart20 k else tagPart21 k) else (if k < 387433784 then tagPart22 k else tagPart23 k))) else (if k < 774841002 then (if k < 774840978 then (if k < 518181301 then tagPart24 k else tagPart25 k) else (if k < 774840990 then tagPart26 k else tagPart27 k)) else (if k < 774841242 then (if k < 774841227 then tagPart28 k else tagPart29 k) else (if k < 774841473 then tagPart30 k else tagPart31 k))))) else (if k < 1564031112 then (if k < 1176610617 then (if k < 774854774 then (if k < 774848131 then (if k < 774847867 then tagPart32 k else tagPart33 k) else (if k < 774854510 then tagPart34 k else tagPart35 k)) else (if k < 1176610380 then (if k < 1036349316 then tagPart36 k else tagPart37 k) else (if k < 1176610389 then tagPart38 k else tagPart39 k))) else (if k < 1181453121 then (if k < 1176610860 then (if k < 1176610629 then tagPart40 k else tagPart41 k) else (if k < 1176610872 then tagPart42 k else tagPart43 k)) else (if k < 1564030872 then (if k < 1186296114 then tagPart44 k else tagPart45 k) else (if k < 1564030884 then tagPart46 k else tagPart47 k)))) else (if k < 1951451619 then (if k < 1951451355 then (if k < 1564031355 then (if k < 1564031124 then tagPart48 k else tagPart49 k) else (if k < 1564031367 then tagPart50 k else tagPart51 k)) else (if k < 1951451378 then (if k < 1951451365 then tagPart52 k else tagPart53 k) else (if k < 1951451604 then tagPart54 k else tagPart55 k))) else (if k < 2353220766 then (if k < 1951451862 then (if k < 1951451847 then tagPart56 k else tagPart57 k) else (if k < 2353220754 then tagPart58 k else tagPart59 k)) else (if k < 2353221006 then (if k < 2353220991 then tagPart60 k else tagPart61 k) else (if k < 2353221237 then tagPart62 k else tagPart63 k)))))) else (if k < 5036466618 then (if k < 3486784413 then (if k < 2740641744 then (if k < 2740641261 then (if k < 2740641237 then (if k < 2358063741 then tagPart64 k else tagPart65 k) else (if k < 2740641249 then tagPart66 k else tagPart67 k)) else (if k < 2740641501 then (if k < 2740641486 then tagPart68 k else tagPart69 k) else (if k < 2740641729 then tagPart70 k else tagPart71 k))) else (if k < 3128061981 then (if k < 3128061741 then (if k < 3128061729 then tagPart72 k else tagPart73 k) else (if k < 3128061752 then tagPart74 k else tagPart75 k)) else (if k < 3128062224 then (if k < 3128061993 then tagPart76 k else tagPart77 k) else (if k < 3399269336 then tagPart78 k else tagPart79 k)))) else (if k < 3486797705 then (if k < 3486784893 then (if k < 3486784650 then (if k < 3486784422 then tagPart80 k else tagPart81 k) else (if k < 3486784662 then tagPart82 k else tagPart83 k)) else (if k < 3486791062 then (if k < 3486784905 then tagPart84 k else tagPart85 k) else (if k < 3486791536 then tagPart86 k else tagPart87 k))) else (if k < 4566904535 then (if k < 3530362581 then (if k < 3486798179 then tagPart88 k else tagPart89 k) else (if k < 3530721285 then tagPart90 k else tagPart91 k)) else (if k < 5036466375 then (if k < 5036466363 then tagPart92 k else tagPart93 k) else (if k < 5036466603 then tagPart94 k else tagPart95 k))))) else (if k < 6973582088 then (if k < 6973568805 then (if k < 5036473492 then (if k < 5036466861 then (if k < 5036466846 then tagPart96 k else tagPart97 k) else (if k < 5036473009 then tagPart98 k else tagPart99 k)) else (if k < 5036480135 then (if k < 5036479652 then tagPart100 k else tagPart101 k) else (if k < 5748357902 then tagPart102 k else tagPart103 k))) else (if k < 6973569069 then (if k < 6973568828 then (if k < 6973568815 then tagPart104 k else tagPart105 k) else (if k < 6973569054 then tagPart106 k else tagPart107 k)) else (if k < 6973569312 then (if k < 6973569297 then tagPart108 k else tagPart109 k) else (if k < 6973575700 then tagPart110 k else tagPart111 k)))) else (if k < 10072932957 then (if k < 7241782986 then (if k < 7060725126 then (if k < 6973582343 then tagPart112 k else tagPart113 k) else (if k < 7060904496 then tagPart114 k else tagPart115 k)) else (if k < 10072932717 then (if k < 8760718534 then tagPart116 k else tagPart117 k) else (if k < 10072932729 then tagPart118 k else tagPart119 k))) else (if k < 10072939357 then (if k < 10072933200 then (if k < 10072932969 then tagPart120 k else tagPart121 k) else (if k < 10072933212 then tagPart122 k else tagPart123 k)) else (if k < 10072946000 then (if k < 10072939612 then tagPart124 k else tagPart125 k) else (if k < 10072946264 then tagPart126 k else tagPart127 k)))))))
def targets : List (List (Fin 32)) := [[], [1], [3], [6], [7], [8], [10], [17], [18], [31], [0, 0, 10], [0, 0, 17], [0, 0, 22], [0, 0, 23], [0, 0, 25], [0, 0, 31], [0, 0, 0], [4, 4, 5], [19, 19, 21], [0, 0, 0, 0, 0, 0, 11, 16, 16], [0, 0, 0, 0, 0, 0, 16, 16, 16], [0, 0, 0, 0, 0, 0, 19, 19, 23], [0, 0, 0, 0, 0, 0, 20, 20, 22], [0, 0, 0, 0, 0, 0, 24, 24, 25], [0, 0, 0, 0, 0, 0, 26, 28, 28], [0, 0, 0, 0, 0, 0, 29, 29, 31], [0, 0, 0, 0, 0, 0, 0, 0, 17], [0, 0, 0, 0, 0, 0, 0, 0, 31], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 28, 28], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 29, 31], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 29, 31]]
end A186564.Local

namespace A186564.Local

abbrev Digit := Fin 3
abbrev Word := List Col

def first (x : Col) : Digit := ⟨x.val / 9, by omega⟩
def middle (x : Col) : Digit := ⟨x.val / 3 % 3, Nat.mod_lt _ (by decide)⟩
def last (x : Col) : Digit := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

def trip (x y z : Digit) : Col := ⟨9*x.val+3*y.val+z.val, by omega⟩

theorem first_trip (x y z : Digit) : first (trip x y z) = x := by
  apply Fin.ext
  simp only [first,trip]
  omega

theorem middle_trip (x y z : Digit) : middle (trip x y z) = y := by
  apply Fin.ext
  simp only [middle,trip]
  omega

theorem last_trip (x y z : Digit) : last (trip x y z) = z := by
  apply Fin.ext
  simp only [last,trip]
  omega

theorem trip_digits (x : Col) : trip (first x) (middle x) (last x) = x := by
  apply Fin.ext
  simp only [first,middle,last,trip]
  omega

def grow {α : Type} (choices : Nat → List α → List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => (grow choices n).flatMap (fun w => (choices n w).map (fun x => x::w))

def valid {α : Type} (p : Nat → List α → α → Bool) : List α → Bool
  | [] => true
  | x::xs => valid p xs && p xs.length xs x

def columnChoices (_ : Nat) : Word → List Col
  | b::c::d::_ => predecessors b c d
  | _ => List.finRange 27

def columnTest (_ : Nat) (tail : Word) (a : Col) : Bool :=
  match tail with
  | b::c::d::_ => isTile a b c d
  | _ => true

def advanceWord (s : Word) (r : List Digit) : Word :=
  List.zipWith (fun a x => trip (middle a) (last a) x) s r

def window (f : Col → Digit) (s : Word) (j : Nat) : Col :=
  trip (f (s.getD j 0)) (f (s.getD (j+1) 0)) (f (s.getD (j+2) 0))

def downTest (s : Word) (k : Nat) (tail : List Digit) (x : Digit) : Bool :=
  match tail with
  | y::z::_ =>
    let j := 6-k
    isTile (window first s j) (window middle s j) (window last s j) (trip x y z)
  | _ => true

def digitChoices (s : Word) (k : Nat) (tail : List Digit) : List Digit :=
  (List.finRange 3).filter (downTest s k tail)

def key (s : Word) : Nat := s.foldl (fun a x => 27*a+x.val) 0
def classOf (s : Word) : Fin 32 := tag (key s)

def successorLabels (s : Word) : List (Fin 32) :=
  ((grow (digitChoices s) 7).map (advanceWord s)).filterMap
    (fun t => if valid columnTest t then some (classOf t) else none)

def insertLabel (a : Fin 32) : List (Fin 32) → List (Fin 32)
  | [] => [a]
  | b::bs => if a.val ≤ b.val then a::b::bs else b::insertLabel a bs

def sortedLabels : List (Fin 32) → List (Fin 32)
  | [] => []
  | a::as => insertLabel a (sortedLabels as)

def reversed (x : Col) : Col := trip (last x) (middle x) (first x)

def canExtend (a b c : Col) : Bool :=
  !(predecessors (reversed c) (reversed b) (reversed a)).isEmpty

def viable (s : Word) : Bool := [0,4,2,1,3].all (fun j =>
  canExtend (window first s j) (window middle s j) (window last s j))

end A186564.Local

namespace A186564.Local

def treeSum (leaf : Word → Nat) : Nat → Nat → Word → Nat
  | 0, _, w => leaf w
  | n+1, k, w => ((columnChoices k w).map (fun x => treeSum leaf n (k+1) (x::w))).sum

def seedsAt (d : Col) : List Word :=
  (List.finRange 27).flatMap fun c => (List.finRange 27).flatMap fun b =>
    (predecessors b c d).map (fun a => [a,b,c,d])

def blockCount (d : Col) : Nat :=
  ((seedsAt d).map (fun w => treeSum (fun _ => 1) 3 4 w)).sum

end A186564.Local

namespace A186564.Local

open A186564Certificate OMA.S_oeis_a186564

theorem listFilteredSum {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h,ih]

theorem sumOfFinRange {n : Nat} (f : Fin n → Int) :
    ((List.finRange n).map f).sum = ∑ x, f x := by
  induction n with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ, Fin.sum_univ_succ]
    simp only [List.map_cons, List.sum_cons, List.map_map]
    exact congrArg (f 0 + ·) (ih (fun i => f i.succ))

theorem flatSum {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    ((l.flatMap g).map f).sum = (l.map (fun w => ((g w).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem splitSum {α : Type} [Fintype α] {k : Nat} (f : (Fin (k+1) → α) → Int) :
    ∑ w, f w = ∑ y : α, ∑ w : Fin k → α, f (Fin.cons y w) := by
  calc
    _ = ∑ p : α × (Fin k → α), f (Fin.cons p.1 p.2) :=
      ((Fin.consEquiv (fun _ : Fin (k+1) => α)).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

theorem growSum {α : Type} [Fintype α] (choices : Nat → List α → List α)
    (p : Nat → List α → α → Bool)
    (each : ∀ k s (g : α → Int), ((choices k s).map g).sum =
      ∑ x, if p k s x then g x else 0) (k : Nat) (f : List α → Int) :
    ((grow choices k).map f).sum =
      ∑ w : Fin k → α, if valid p (List.ofFn w) then f (List.ofFn w) else 0 := by
  induction k generalizing f with
  | zero => simp [grow, valid, List.ofFn_zero]
  | succ k ih =>
    rw [grow, flatSum, ih]
    rw [splitSum (k := k) (fun w => if valid p (List.ofFn w) then f (List.ofFn w) else 0),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp only [List.map_map, Function.comp_def, each, List.ofFn_cons, valid, List.length_ofFn]
    by_cases hw : valid p (List.ofFn w) = true <;> simp [hw]


end A186564.Local

/- The finite enumerator counts each valid word with its original weight. -/
namespace A186564.Local
open A186564Certificate OMA.S_oeis_a186564

theorem columnEach (k : Nat) (s : Word) (g : Col → Int) :
    ((columnChoices k s).map g).sum = ∑ x, if columnTest k s x then g x else 0 := by
  match s with
  | b::c::d::t =>
    simp only [columnChoices, columnTest, predecessors_eq, listFilteredSum, sumOfFinRange]
    apply Finset.sum_congr rfl
    intro x _
    simp only [isTile_iff]
  | [] => simpa [columnChoices,columnTest] using sumOfFinRange g
  | [_] => simpa [columnChoices,columnTest] using sumOfFinRange g
  | [_,_] => simpa [columnChoices,columnTest] using sumOfFinRange g

theorem digitEach (s : Word) (k : Nat) (t : List Digit) (g : Digit → Int) :
    ((digitChoices s k t).map g).sum = ∑ x, if downTest s k t x then g x else 0 := by
  rw [digitChoices,listFilteredSum,sumOfFinRange]

end A186564.Local

/- Relate a column word and its local matrix products to the arrays in the statement. -/
namespace A186564.Local

open A186564.Tiles A186564Certificate OMA.S_oeis_a186564

def choose3 {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i.val = 0 then a else if i.val = 1 then b else c

def rowsN (a b c : Col) : Matrix (Fin 3) (Fin 3) Nat := Matrix.of
  (fun i j => entry (decode (choose3 a b c i)) j)

def rowsZ (a b c : Col) : Matrix (Fin 3) (Fin 3) Int :=
  (rowsN a b c).map (fun x => (x : Int))

theorem test_nat (a b c d : Col) : test a b c d = true ↔
    rowsN a b c * rowsN b c d = rowsN b c d * rowsN a b c := by
  let A := rowsN a b c
  let B := rowsN b c d
  have eqm : A*B = B*A ↔ ∀ i j : Fin 3, (A*B) i j = (B*A) i j :=
    ⟨fun h i j => congrArg (fun m : Matrix (Fin 3) (Fin 3) Nat => m i j) h, Matrix.ext⟩
  change test a b c d = true ↔ A*B = B*A
  rw [eqm]
  simp [test,legal,sameRow,dot,A,B,Matrix.mul_apply,Fin.sum_univ_three,
    rowsN,choose3,entry,Fin.forall_fin_succ]
  tauto

theorem castComm (A B : Matrix (Fin 3) (Fin 3) Nat) :
    A*B = B*A ↔ (A.map (fun x => (x : Int))) * (B.map (fun x => (x : Int))) =
      (B.map (fun x => (x : Int))) * (A.map (fun x => (x : Int))) := by
  have prod (X Y : Matrix (Fin 3) (Fin 3) Nat) (i j : Fin 3) :
      (X.map (fun x => (x : Int)) * Y.map (fun x => (x : Int))) i j = ((X*Y) i j : Int) := by
    simp [Matrix.mul_apply]
  constructor
  · intro h
    ext i j
    rw [prod,prod,h]
  · intro h
    ext i j
    have z := congrArg (fun m : Matrix (Fin 3) (Fin 3) Int => m i j) h
    change (A.map (fun x => (x : Int)) * B.map (fun x => (x : Int))) i j =
      (B.map (fun x => (x : Int)) * A.map (fun x => (x : Int))) i j at z
    rw [prod,prod] at z
    exact_mod_cast z

theorem test_matrix (a b c d : Col) : test a b c d = true ↔
    rowsZ a b c * rowsZ b c d = rowsZ b c d * rowsZ a b c :=
  (test_nat a b c d).trans (castComm _ _)

def colsOf (s : Strip) : Fin 7 → Col := fun j => trip (s.1 j) (s.2.1 j) (s.2.2 j)
def fromCols (w : Fin 7 → Col) : Strip :=
  (fun j => first (w j),fun j => middle (w j),fun j => last (w j))

def colEquiv : Strip ≃ (Fin 7 → Col) where
  toFun := colsOf
  invFun := fromCols
  left_inv s := by simp [fromCols,colsOf,first_trip,middle_trip,last_trip]
  right_inv w := by funext j; exact trip_digits (w j)

def stripWord (s : Strip) : Word := List.ofFn (colsOf s)

def readDigit (r : Row) (j : Nat) : Digit := if h : j < 7 then r ⟨j,h⟩ else 0
def readCol (s : Strip) (j : Nat) := trip (readDigit s.1 j) (readDigit s.2.1 j) (readDigit s.2.2 j)
def readTriple (r : Row) (j : Nat) := trip (readDigit r j) (readDigit r (j+1)) (readDigit r (j+2))

theorem decoded (x y z : Digit) (j : Fin 3) :
    entry (decode (trip x y z)) j = (choose3 x y z j).val := by
  fin_cases j
  · exact congrArg Fin.val (first_trip x y z)
  · exact congrArg Fin.val (middle_trip x y z)
  · exact congrArg Fin.val (last_trip x y z)

theorem headCols (s : Strip) (j : Nat) (hj : j < 5) :
    headBlock s j = (rowsZ (readCol s j) (readCol s (j+1)) (readCol s (j+2))).transpose := by
  have h0 : j < 7 := by omega
  have h1 : j+1 < 7 := by omega
  have h2 : j+2 < 7 := by omega
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp (disch := omega) [headBlock,blk,ent,pack,rowsZ,rowsN,choose3,readCol,decoded,
      readDigit,Matrix.transpose_apply,h0,h1,h2] <;> rfl

theorem headRows (s : Strip) (j : Nat) (hj : j < 5) :
    headBlock s j = rowsZ (readTriple s.1 j) (readTriple s.2.1 j) (readTriple s.2.2 j) := by
  have h0 : j < 7 := by omega
  have h1 : j+1 < 7 := by omega
  have h2 : j+2 < 7 := by omega
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp (disch := omega) [headBlock,blk,ent,pack,rowsZ,rowsN,choose3,readTriple,decoded,readDigit,h0,h1,h2] <;> rfl

theorem transposeComm (A B : Matrix (Fin 3) (Fin 3) Int) :
    A.transpose * B.transpose = B.transpose * A.transpose ↔ A*B = B*A := by
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
  exact ⟨fun h => (Matrix.transpose_injective h).symm, fun h => congrArg Matrix.transpose h.symm⟩

end A186564.Local

namespace A186564.Local

open A186564Certificate OMA.S_oeis_a186564

theorem seven {α : Type} (w : Fin 7 → α) :
    List.ofFn w = [w 0,w 1,w 2,w 3,w 4,w 5,w 6] := by rfl

theorem fourWindows (s : Strip) : valid columnTest (stripWord s) = true ↔
    ∀ j : Fin 4, test (readCol s j) (readCol s (j.val+1)) (readCol s (j.val+2))
      (readCol s (j.val+3)) = true := by
  rw [stripWord,seven]
  simp [valid,columnTest,isTile_iff,Fin.forall_fin_succ,readCol,readDigit,colsOf]
  tauto

theorem fiveWindows (s : Strip) (r : Row) :
    valid (downTest (stripWord s)) (List.ofFn r) = true ↔
      ∀ j : Fin 5, test (readTriple s.1 j) (readTriple s.2.1 j)
        (readTriple s.2.2 j) (readTriple r j) = true := by
  rw [stripWord,seven,seven]
  simp [valid,downTest,window,isTile_iff,Fin.forall_fin_succ,readTriple,readDigit,
    colsOf,first_trip,middle_trip,last_trip,List.getD]
  tauto

theorem horizontalEquiv (s : Strip) : valid columnTest (stripWord s) = true ↔
    ∀ j : Fin 4, headBlock s j * headBlock s (j.val+1) =
      headBlock s (j.val+1) * headBlock s j := by
  rw [fourWindows]
  apply forall_congr'
  intro j
  rw [headCols s j (by omega),headCols s (j.val+1) (by omega),transposeComm]
  exact test_matrix _ _ _ _

theorem goodWord (s : Strip) : Good (n := 1) (pack s Fin.elim0) ↔
    valid columnTest (stripWord s) = true := by
  rw [horizontalEquiv]
  constructor
  · intro h j
    exact h.1 0 j
  · intro h
    constructor
    · intro i j
      have z : i=0 := Subsingleton.elim _ _
      exact z ▸ h j
    · intro i
      exact Fin.elim0 i

theorem compatibleWord (s : Strip) (r : Row) : compatible s (advance s r) ↔
    valid columnTest (stripWord s) = true ∧ valid (downTest (stripWord s)) (List.ofFn r) = true := by
  rw [horizontalEquiv,fiveWindows]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro j
  rw [headRows s j j.isLt,headRows (advance s r) j j.isLt]
  exact (test_matrix _ _ _ _).symm

theorem advance_eq_word (s : Strip) (r : Row) :
    advanceWord (stripWord s) (List.ofFn r) = stripWord (advance s r) := by
  simp [stripWord,advanceWord,colsOf,middle_trip,last_trip,advance]

end A186564.Local

namespace A186564.Local

def leaves : Nat → Nat → Word → List Word
  | 0, _, w => [w]
  | n+1, k, w => (columnChoices k w).flatMap (fun x => leaves n (k+1) (x::w))

def blockWords (d : Col) : List Word := (seedsAt d).flatMap (leaves 3 4)

theorem flatSingleton {α β : Type} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem leaves_snoc (n k : Nat) (w : Word) :
    (leaves n k w).flatMap (fun t => (columnChoices (k+n) t).map (fun x => x::t)) =
      leaves (n+1) k w := by
  induction n generalizing k w with
  | zero => simp [leaves,flatSingleton]
  | succ n ih =>
    simp only [leaves, List.flatMap_assoc]
    have eq : k+(n+1) = k+1+n := by omega
    rw [eq]
    simp only [ih]
    rfl

theorem grow_leaves (k : Nat) : grow columnChoices k = leaves k 0 [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [grow,ih]
    exact leaves_snoc k 0 []

theorem leavesAppend (m n k : Nat) (w : Word) :
    leaves (m+n) k w = (leaves m k w).flatMap (leaves n (k+m)) := by
  induction m generalizing k w with
  | zero => simp [leaves]
  | succ m ih =>
    have eq : m+1+n = (m+n)+1 := by omega
    have eq' : k+(m+1) = k+1+m := by omega
    rw [eq, leaves, leaves, List.flatMap_assoc, eq']
    simp only [ih]

theorem seedWords (d : Col) : leaves 3 1 [d] = seedsAt d := by
  simp [leaves, columnChoices, seedsAt,flatSingleton]

theorem words_decompose : grow columnChoices 7 =
    (List.finRange 27).flatMap blockWords := by
  rw [grow_leaves]
  change (List.finRange 27).flatMap (fun d => leaves 6 1 [d]) = _
  have split (d : Col) : leaves 6 1 [d] = blockWords d := by
    simpa only [seedWords,blockWords] using leavesAppend 3 3 1 [d]
  simp only [split]

theorem treeSum_eq (leaf : Word → Nat) (n k : Nat) (w : Word) :
    treeSum leaf n k w = ((leaves n k w).map leaf).sum := by
  induction n generalizing k w with
  | zero => simp [leaves,treeSum]
  | succ n ih =>
    rw [leaves,treeSum]
    generalize columnChoices k w = opts
    induction opts with
    | nil => rfl
    | cons a opts h =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
      rw [h,ih]

theorem blockLength (d : Col) : (blockWords d).length = blockCount d := by
  unfold blockWords blockCount
  generalize seedsAt d = opts
  induction opts with
  | nil => rfl
  | cons a opts h => simp [treeSum_eq,h]

end A186564.Local

/- Compute the number of admissible strips for each of the 27 choices of rightmost column. -/
namespace A186564.Local
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block0Certificate : PLift (blockCount 0 = 410) := by
  constructor
  decide +kernel

theorem block0 : blockCount 0 = 410 := block0Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block1Certificate : PLift (blockCount 1 = 590) := by
  constructor
  decide +kernel

theorem block1 : blockCount 1 = 590 := block1Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block2Certificate : PLift (blockCount 2 = 597) := by
  constructor
  decide +kernel

theorem block2 : blockCount 2 = 597 := block2Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block3Certificate : PLift (blockCount 3 = 390) := by
  constructor
  decide +kernel

theorem block3 : blockCount 3 = 390 := block3Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block4Certificate : PLift (blockCount 4 = 499) := by
  constructor
  decide +kernel

theorem block4 : blockCount 4 = 499 := block4Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block5Certificate : PLift (blockCount 5 = 511) := by
  constructor
  decide +kernel

theorem block5 : blockCount 5 = 511 := block5Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block6Certificate : PLift (blockCount 6 = 394) := by
  constructor
  decide +kernel

theorem block6 : blockCount 6 = 394 := block6Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block7Certificate : PLift (blockCount 7 = 497) := by
  constructor
  decide +kernel

theorem block7 : blockCount 7 = 497 := block7Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block8Certificate : PLift (blockCount 8 = 492) := by
  constructor
  decide +kernel

theorem block8 : blockCount 8 = 492 := block8Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block9Certificate : PLift (blockCount 9 = 335) := by
  constructor
  decide +kernel

theorem block9 : blockCount 9 = 335 := block9Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block10Certificate : PLift (blockCount 10 = 469) := by
  constructor
  decide +kernel

theorem block10 : blockCount 10 = 469 := block10Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block11Certificate : PLift (blockCount 11 = 460) := by
  constructor
  decide +kernel

theorem block11 : blockCount 11 = 460 := block11Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block12Certificate : PLift (blockCount 12 = 340) := by
  constructor
  decide +kernel

theorem block12 : blockCount 12 = 340 := block12Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block13Certificate : PLift (blockCount 13 = 503) := by
  constructor
  decide +kernel

theorem block13 : blockCount 13 = 503 := block13Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block14Certificate : PLift (blockCount 14 = 498) := by
  constructor
  decide +kernel

theorem block14 : blockCount 14 = 498 := block14Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block15Certificate : PLift (blockCount 15 = 336) := by
  constructor
  decide +kernel

theorem block15 : blockCount 15 = 336 := block15Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block16Certificate : PLift (blockCount 16 = 489) := by
  constructor
  decide +kernel

theorem block16 : blockCount 16 = 489 := block16Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block17Certificate : PLift (blockCount 17 = 473) := by
  constructor
  decide +kernel

theorem block17 : blockCount 17 = 473 := block17Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block18Certificate : PLift (blockCount 18 = 339) := by
  constructor
  decide +kernel

theorem block18 : blockCount 18 = 339 := block18Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block19Certificate : PLift (blockCount 19 = 460) := by
  constructor
  decide +kernel

theorem block19 : blockCount 19 = 460 := block19Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block20Certificate : PLift (blockCount 20 = 459) := by
  constructor
  decide +kernel

theorem block20 : blockCount 20 = 459 := block20Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block21Certificate : PLift (blockCount 21 = 335) := by
  constructor
  decide +kernel

theorem block21 : blockCount 21 = 335 := block21Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block22Certificate : PLift (blockCount 22 = 459) := by
  constructor
  decide +kernel

theorem block22 : blockCount 22 = 459 := block22Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block23Certificate : PLift (blockCount 23 = 485) := by
  constructor
  decide +kernel

theorem block23 : blockCount 23 = 485 := block23Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block24Certificate : PLift (blockCount 24 = 334) := by
  constructor
  decide +kernel

theorem block24 : blockCount 24 = 334 := block24Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block25Certificate : PLift (blockCount 25 = 472) := by
  constructor
  decide +kernel

theorem block25 : blockCount 25 = 472 := block25Certificate.down
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def block26Certificate : PLift (blockCount 26 = 496) := by
  constructor
  decide +kernel

theorem block26 : blockCount 26 = 496 := block26Certificate.down
end A186564.Local

namespace A186564.Local

open A186564Certificate OMA.S_oeis_a186564

theorem baseWays (s : Strip) : ways 0 s =
    if valid columnTest (stripWord s) then 1 else 0 := by
  unfold ways
  rw [Fintype.sum_unique]
  have h (w : Fin 0 → Row) :
      Good (n := 1) (pack s w) ↔ valid columnTest (stripWord s) = true := by
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    rw [hw]
    exact goodWord s
  simp only [h]

theorem counted_length {α : Type} (l : List α) :
    (l.map (fun _ => (1 : Int))).sum = (l.length : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp; omega

theorem totalWords : (a 1 : Int) = ((grow columnChoices 7).length : Int) := by
  calc
    _ = ∑ s : Strip, ways 0 s := total 0
    _ = ∑ w : Fin 7 → Col, ways 0 (fromCols w) := (colEquiv.symm.sum_comp _).symm
    _ = ∑ w : Fin 7 → Col, if valid columnTest (List.ofFn w) then (1 : Int) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [baseWays]
      have h : colsOf (fromCols w) = w := colEquiv.right_inv w
      simp [stripWord,h]
    _ = (((grow columnChoices 7).map (fun _ => (1 : Int))).sum) :=
      (growSum columnChoices columnTest columnEach 7 (fun _ => 1)).symm
    _ = _ := counted_length _

theorem wordCount : (grow columnChoices 7).length = 12122 := by
  rw [words_decompose,List.length_flatMap]
  simp_rw [blockLength]
  change [blockCount 0,blockCount 1,blockCount 2,blockCount 3,blockCount 4,
    blockCount 5,blockCount 6,blockCount 7,blockCount 8,blockCount 9,blockCount 10,
    blockCount 11,blockCount 12,blockCount 13,blockCount 14,blockCount 15,blockCount 16,
    blockCount 17,blockCount 18,blockCount 19,blockCount 20,blockCount 21,blockCount 22,
    blockCount 23,blockCount 24,blockCount 25,blockCount 26].sum = 12122
  rw [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,
    block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,
    block21,block22,block23,block24,block25,block26]
  decide

theorem a_one : a 1 = 12122 := by exact_mod_cast totalWords.trans (congrArg (fun n : Nat => (n : Int)) wordCount)

end A186564.Local

/- Reversing the order of rows and columns gives a test for possible bottom rows. -/
namespace A186564.Local

open A186564.Tiles A186564Certificate OMA.S_oeis_a186564

def turn (A : Matrix (Fin 3) (Fin 3) Int) : Matrix (Fin 3) (Fin 3) Int :=
  Matrix.of (fun i j => A i.rev j.rev)

theorem turnMul (A B : Matrix (Fin 3) (Fin 3) Int) : turn (A*B) = turn A * turn B := by
  ext i j
  simp [turn, Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem turnRows (a b c : Col) :
    turn (rowsZ a b c) = rowsZ (reversed c) (reversed b) (reversed a) := by
  have digit (x : Col) (k : Fin 3) :
      entry (decode (reversed x)) k = entry (decode x) k.rev := by
    rw [reversed,decoded]
    fin_cases k <;> rfl
  ext i j
  fin_cases i
  · exact congrArg (fun x : Nat => (x : Int)) (digit c j).symm
  · exact congrArg (fun x : Nat => (x : Int)) (digit b j).symm
  · exact congrArg (fun x : Nat => (x : Int)) (digit a j).symm

theorem reverseTest {a b c d : Col} (h : test a b c d = true) :
    test (reversed d) (reversed c) (reversed b) (reversed a) = true := by
  apply (test_matrix _ _ _ _).mpr
  have z := congrArg turn ((test_matrix _ _ _ _).mp h)
  rw [turnMul,turnMul,turnRows,turnRows] at z
  exact z.symm

theorem can_of_test {a b c d : Col} (h : test a b c d = true) : canExtend a b c = true := by
  have m := (isTile_iff _ _ _ _).mpr (reverseTest h)
  unfold isTile at m
  unfold canExtend
  cases e : predecessors (reversed c) (reversed b) (reversed a) <;> simp_all

end A186564.Local

/- When adding a bottom row, reject a partial row as soon as a horizontal or vertical pair fails to commute. -/
namespace A186564.Local

def jointChildren (s : Word) (a : Col) (k : Nat) (p : List Digit × Word) : List (List Digit × Word) :=
  (digitChoices s k p.1).filterMap (fun x =>
    let b := trip (middle a) (last a) x
    if columnTest p.2.length p.2 b then some (x::p.1,b::p.2) else none)

def jointRows (s : Word) : Word → List (List Digit × Word)
  | [] => [([],[])]
  | a::t => (jointRows s t).flatMap (jointChildren s a t.length)

def jointLabels (s : Word) : List (Fin 32) := (jointRows s s).map (fun p => classOf p.2)

def jointEdges (s : Word) : Bool :=
  if viable s then sortedLabels (jointLabels s) == targets.getD (classOf s).val []
  else (targets.getD (classOf s).val []).isEmpty

end A186564.Local

namespace A186564.Local

def attachRow (s : Word) (r : List Digit) : Option (List Digit × Word) :=
  let t := advanceWord s r
  if valid columnTest t then some (r,t) else none

theorem joint_step (s : Word) (a : Col) (t : Word) (rows : List (List Digit)) :
    ((rows.filterMap (attachRow t)).flatMap (jointChildren s a t.length)) =
      (rows.flatMap (fun w => (digitChoices s t.length w).map (fun x => x::w))).filterMap (attachRow (a::t)) := by
  induction rows with
  | nil => rfl
  | cons w rows ih =>
    rw [List.flatMap_cons,List.filterMap_append,List.filterMap_map]
    cases ht : valid columnTest (advanceWord t w) <;>
      simp [attachRow,advanceWord,valid,jointChildren,Function.comp_def,ht,ih] at *

theorem joint_rows_eq (s t : Word) : jointRows s t =
    (grow (digitChoices s) t.length).filterMap (attachRow t) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [jointRows,ih,joint_step]
    rfl

theorem joint_labels_eq (s : Word) (h : s.length = 7) : jointLabels s = successorLabels s := by
  rw [jointLabels,joint_rows_eq,h,successorLabels,List.map_filterMap,List.filterMap_map]
  congr 1
  funext r
  change (attachRow s r).map _ = if valid columnTest (advanceWord s r) then some _ else none
  cases hv : valid columnTest (advanceWord s r) <;> simp [attachRow,hv]

end A186564.Local

/- Translate the labels of all possible successors into the original transfer operator. -/
namespace A186564.Local

open A186564Certificate OMA.S_oeis_a186564

def assignment (s : Strip) : Option ClassId :=
  if valid columnTest (stripWord s) then some (classOf (stripWord s)) else none

theorem start_model : ways 0 = liftClasses assignment (fun _ => 1) := by
  funext s
  unfold ways
  rw [Fintype.sum_unique]
  have equiv (w : Fin 0 → Row) : Good (n := 1) (pack s w) ↔
      valid columnTest (stripWord s) = true := by
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    rw [hw]
    exact goodWord s
  change _ = (assignment s).elim 0 (fun _ => 1)
  simp only [equiv,assignment]
  split <;> rfl

theorem firstWindow (s : Strip) (j : Fin 5) :
    window first (stripWord s) j = readTriple s.1 j ∧
    window middle (stripWord s) j = readTriple s.2.1 j ∧
    window last (stripWord s) j = readTriple s.2.2 j := by
  fin_cases j <;> simp [window,stripWord,colsOf,readTriple,readDigit,
    first_trip,middle_trip,last_trip,List.getD]

theorem viable_of_compatible (s : Strip) (r : Row) (h : compatible s (advance s r)) :
    viable (stripWord s) = true := by
  have z := (fiveWindows s r).mp ((compatibleWord s r).mp h).2
  apply List.all_eq_true.mpr
  intro j hj
  have h5 : j < 5 := by simp at hj; omega
  let v : Fin 5 := ⟨j,h5⟩
  have windows := firstWindow s v
  change canExtend (window first (stripWord s) v) (window middle (stripWord s) v)
    (window last (stripWord s) v) = true
  rw [windows.1,windows.2.1,windows.2.2]
  exact can_of_test (z v)

theorem labelsSum (s : Word) (f : ClassId → Int) (l : List (List Digit)) :
    (((l.map (advanceWord s)).filterMap (fun t => if valid columnTest t
        then some (classOf t) else none)).map f).sum =
    (l.map (fun r => if valid columnTest (advanceWord s r)
        then f (classOf (advanceWord s r)) else 0)).sum := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    cases h : valid columnTest (advanceWord s r) <;> simpa [h] using ih

theorem transfer_eval (f : Strip → Int) (s : Strip) :
    transfer f s = ∑ r : Row, if compatible s (advance s r) then f (advance s r) else 0 := rfl

theorem successor_sum (s : Strip) (hs : valid columnTest (stripWord s) = true)
    (f : ClassId → Int) : ((successorLabels (stripWord s)).map f).sum =
      transfer (liftClasses assignment f) s := by
  rw [successorLabels,labelsSum,growSum _ _ (digitEach _) 7,transfer_eval]
  apply Finset.sum_congr rfl
  intro r _
  change _ = if compatible s (advance s r) then (assignment (advance s r)).elim 0 f else 0
  rw [advance_eq_word]
  by_cases h : valid (downTest (stripWord s)) (List.ofFn r) = true
  · have h' := (compatibleWord s r).mpr ⟨hs,h⟩
    simp only [if_pos h,if_pos h',assignment]
    split <;> rfl
  · have h' : ¬ compatible s (advance s r) := fun q => h ((compatibleWord s r).mp q).2
    simp only [if_neg h,if_neg h']

theorem jointSuccessor_sum (s : Strip) (hs : valid columnTest (stripWord s) = true)
    (f : ClassId → Int) : ((jointLabels (stripWord s)).map f).sum =
      transfer (liftClasses assignment f) s := by
  have hlen : (stripWord s).length = 7 := List.length_ofFn
  rw [joint_labels_eq (stripWord s) hlen,successor_sum s hs]

theorem sorted_perm (l : List ClassId) : (sortedLabels l).Perm l := by
  have ins (a : ClassId) (v : List ClassId) : (insertLabel a v).Perm (a::v) := by
    induction v with
    | nil => exact List.Perm.refl _
    | cons b v ih =>
      rw [insertLabel]
      split
      · exact List.Perm.refl _
      · exact (ih.cons b).trans (List.Perm.swap _ _ _)
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (ins a _).trans (ih.cons a)

theorem target_value (c i : ClassId) :
    ((targets.getD c.val []).map (indicator i)).sum = quotientStep (indicator i) c := by
  have h : ∀ u v : ClassId,
      ((targets.getD u.val []).map (indicator v)).sum = quotientStep (indicator v) u := by decide
  exact h c i

theorem class_edges (cert : ∀ s : Strip, valid columnTest (stripWord s) = true →
    jointEdges (stripWord s) = true) (i : ClassId) :
    transfer (liftClasses assignment (indicator i)) = liftClasses assignment (quotientStep (indicator i)) := by
  funext s
  change _ = (assignment s).elim 0 (quotientStep (indicator i))
  by_cases hs : valid columnTest (stripWord s) = true
  · simp only [assignment,if_pos hs,Option.elim_some]
    have h := cert s hs
    by_cases hv : viable (stripWord s) = true
    · have same : sortedLabels (jointLabels (stripWord s)) =
          targets.getD (classOf (stripWord s)).val [] := by simpa [jointEdges,hv] using h
      rw [← jointSuccessor_sum s hs, ← target_value]
      have perm := (sorted_perm (jointLabels (stripWord s))).symm
      rw [same] at perm
      exact (perm.map (indicator i)).sum_eq
    · have empty : targets.getD (classOf (stripWord s)).val [] = [] := by
        simpa [jointEdges,hv] using h
      rw [← target_value,empty,transfer_eval]
      apply Finset.sum_eq_zero
      intro r _
      exact if_neg (fun q => hv (viable_of_compatible s r q))
  · simp only [assignment,if_neg hs,Option.elim_none]
    rw [transfer_eval]
    apply Finset.sum_eq_zero
    intro r _
    exact if_neg (fun q => hs ((compatibleWord s r).mp q).1)

end A186564.Local

/- The finite certificate lists the strips needing an individual check and their claimed class labels. -/
namespace A186564.Local

def focus (w : Word) : Bool := viable w || !(classOf w == 0)

def consistent (p : Word × Fin 32) : Bool := (classOf p.1 == p.2) && jointEdges p.1

def group0_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,0],31)]

def group0_1 : List (Word × Fin 32) := [([1,0,0,0,0,0,0],29)]

def group0_2 : List (Word × Fin 32) := [([2,0,0,0,0,0,0],29)]

def group0_3 : List (Word × Fin 32) := [([9,0,0,0,0,0,0],27),([13,0,0,0,0,0,0],10)]

def group0_4 : List (Word × Fin 32) := [([18,0,0,0,0,0,0],27),([26,0,0,0,0,0,0],10),([0,1,0,0,0,0,0],0),([1,1,0,0,0,0,0],0),([2,1,0,0,0,0,0],0)]

def group0_5 : List (Word × Fin 32) := [([3,1,0,0,0,0,0],26),([4,1,0,0,0,0,0],28)]

def group0_6 : List (Word × Fin 32) := [([5,1,0,0,0,0,0],28),([0,2,0,0,0,0,0],0),([1,2,0,0,0,0,0],0),([2,2,0,0,0,0,0],0),([6,2,0,0,0,0,0],26)]

def group0_7 : List (Word × Fin 32) := [([7,2,0,0,0,0,0],28),([8,2,0,0,0,0,0],28)]

def group0_8 : List (Word × Fin 32) := [([9,3,1,0,0,0,0],17),([18,6,2,0,0,0,0],17),([0,9,3,1,0,0,0],5),([1,9,3,1,0,0,0],4),([2,9,3,1,0,0,0],4)]

def group0_9 : List (Word × Fin 32) := [([0,18,6,2,0,0,0],5),([1,18,6,2,0,0,0],4),([2,18,6,2,0,0,0],4),([0,0,9,3,1,0,0],8),([3,1,9,3,1,0,0],7)]

def group0_10 : List (Word × Fin 32) := [([6,2,9,3,1,0,0],7),([0,0,18,6,2,0,0],8),([3,1,18,6,2,0,0],7),([6,2,18,6,2,0,0],7),([0,0,0,9,3,1,0],18)]

def group0_11 : List (Word × Fin 32) := [([9,3,1,9,3,1,0],17),([18,6,2,9,3,1,0],17),([0,0,0,18,6,2,0],18),([9,3,1,18,6,2,0],17),([18,6,2,18,6,2,0],17)]

def group0_12 : List (Word × Fin 32) := [([0,0,0,0,0,9,0],30)]

def group0_13 : List (Word × Fin 32) := [([1,0,0,0,0,9,0],29)]

def group0_14 : List (Word × Fin 32) := [([2,0,0,0,0,9,0],29)]

def group0_15 : List (Word × Fin 32) := [([9,0,0,0,0,9,0],27),([13,0,0,0,0,9,0],10)]

def group0_16 : List (Word × Fin 32) := [([18,0,0,0,0,9,0],27),([26,0,0,0,0,9,0],10),([0,1,0,0,0,9,0],0),([1,1,0,0,0,9,0],0),([2,1,0,0,0,9,0],0)]

def group0_17 : List (Word × Fin 32) := [([3,1,0,0,0,9,0],26),([4,1,0,0,0,9,0],28)]

def group0_18 : List (Word × Fin 32) := [([5,1,0,0,0,9,0],28),([0,2,0,0,0,9,0],0),([1,2,0,0,0,9,0],0),([2,2,0,0,0,9,0],0),([6,2,0,0,0,9,0],26)]

def group0_19 : List (Word × Fin 32) := [([7,2,0,0,0,9,0],28),([8,2,0,0,0,9,0],28)]

def group0_20 : List (Word × Fin 32) := [([0,0,0,0,0,18,0],30)]

def group0_21 : List (Word × Fin 32) := [([1,0,0,0,0,18,0],29)]

def group0_22 : List (Word × Fin 32) := [([2,0,0,0,0,18,0],29)]

def group0_23 : List (Word × Fin 32) := [([9,0,0,0,0,18,0],27),([13,0,0,0,0,18,0],10)]

def group0_24 : List (Word × Fin 32) := [([18,0,0,0,0,18,0],27),([26,0,0,0,0,18,0],10),([0,1,0,0,0,18,0],0),([1,1,0,0,0,18,0],0),([2,1,0,0,0,18,0],0)]

def group0_25 : List (Word × Fin 32) := [([3,1,0,0,0,18,0],26),([4,1,0,0,0,18,0],28)]

def group0_26 : List (Word × Fin 32) := [([5,1,0,0,0,18,0],28),([0,2,0,0,0,18,0],0),([1,2,0,0,0,18,0],0),([2,2,0,0,0,18,0],0),([6,2,0,0,0,18,0],26)]

def group0_27 : List (Word × Fin 32) := [([7,2,0,0,0,18,0],28),([8,2,0,0,0,18,0],28)]

def focus0 : List (Word × Fin 32) := group0_0 ++ group0_1 ++ group0_2 ++ group0_3 ++ group0_4 ++ group0_5 ++ group0_6 ++ group0_7 ++ group0_8 ++ group0_9 ++ group0_10 ++ group0_11 ++ group0_12 ++ group0_13 ++ group0_14 ++ group0_15 ++ group0_16 ++ group0_17 ++ group0_18 ++ group0_19 ++ group0_20 ++ group0_21 ++ group0_22 ++ group0_23 ++ group0_24 ++ group0_25 ++ group0_26 ++ group0_27

def group1_0 : List (Word × Fin 32) := [([0,0,0,0,9,3,1],21),([1,0,0,0,9,3,1],19)]

def group1_1 : List (Word × Fin 32) := [([2,0,0,0,9,3,1],19),([9,0,0,0,9,3,1],13),([13,0,0,0,9,3,1],2),([18,0,0,0,9,3,1],13),([26,0,0,0,9,3,1],2)]

def group1_2 : List (Word × Fin 32) := [([0,9,3,1,9,3,1],5),([1,9,3,1,9,3,1],4),([2,9,3,1,9,3,1],4),([0,18,6,2,9,3,1],5),([1,18,6,2,9,3,1],4)]

def group1_3 : List (Word × Fin 32) := [([2,18,6,2,9,3,1],4)]

def focus1 : List (Word × Fin 32) := group1_0 ++ group1_1 ++ group1_2 ++ group1_3

def group2_0 : List (Word × Fin 32) := [([0,0,0,0,18,6,2],21),([1,0,0,0,18,6,2],19)]

def group2_1 : List (Word × Fin 32) := [([2,0,0,0,18,6,2],19),([9,0,0,0,18,6,2],13),([13,0,0,0,18,6,2],2),([18,0,0,0,18,6,2],13),([26,0,0,0,18,6,2],2)]

def group2_2 : List (Word × Fin 32) := [([0,9,3,1,18,6,2],5),([1,9,3,1,18,6,2],4),([2,9,3,1,18,6,2],4),([0,18,6,2,18,6,2],5),([1,18,6,2,18,6,2],4)]

def group2_3 : List (Word × Fin 32) := [([2,18,6,2,18,6,2],4)]

def focus2 : List (Word × Fin 32) := group2_0 ++ group2_1 ++ group2_2 ++ group2_3

def group3_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,3],23),([1,0,0,0,0,0,3],19)]

def group3_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,3],19),([9,0,0,0,0,0,3],14),([13,0,0,0,0,0,3],3),([18,0,0,0,0,0,3],14),([26,0,0,0,0,0,3],3)]

def group3_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,3],0),([1,1,0,0,0,0,3],0),([2,1,0,0,0,0,3],0),([3,1,0,0,0,0,3],11),([4,1,0,0,0,0,3],16)]

def group3_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,3],16),([0,2,0,0,0,0,3],0),([1,2,0,0,0,0,3],0),([2,2,0,0,0,0,3],0),([6,2,0,0,0,0,3],11)]

def group3_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,3],16),([8,2,0,0,0,0,3],16),([9,3,1,0,0,0,3],0),([18,6,2,0,0,0,3],0),([0,0,0,0,0,9,3],23)]

def group3_5 : List (Word × Fin 32) := [([1,0,0,0,0,9,3],19),([2,0,0,0,0,9,3],19)]

def group3_6 : List (Word × Fin 32) := [([9,0,0,0,0,9,3],14),([13,0,0,0,0,9,3],3),([18,0,0,0,0,9,3],14),([26,0,0,0,0,9,3],3),([0,1,0,0,0,9,3],0)]

def group3_7 : List (Word × Fin 32) := [([1,1,0,0,0,9,3],0),([2,1,0,0,0,9,3],0),([3,1,0,0,0,9,3],11),([4,1,0,0,0,9,3],16),([5,1,0,0,0,9,3],16)]

def group3_8 : List (Word × Fin 32) := [([0,2,0,0,0,9,3],0),([1,2,0,0,0,9,3],0),([2,2,0,0,0,9,3],0),([6,2,0,0,0,9,3],11),([7,2,0,0,0,9,3],16)]

def group3_9 : List (Word × Fin 32) := [([8,2,0,0,0,9,3],16),([0,0,9,3,1,9,3],8),([3,1,9,3,1,9,3],7),([6,2,9,3,1,9,3],7),([0,0,18,6,2,9,3],8)]

def group3_10 : List (Word × Fin 32) := [([3,1,18,6,2,9,3],7),([6,2,18,6,2,9,3],7),([0,0,0,0,0,18,3],23)]

def group3_11 : List (Word × Fin 32) := [([1,0,0,0,0,18,3],19),([2,0,0,0,0,18,3],19)]

def group3_12 : List (Word × Fin 32) := [([9,0,0,0,0,18,3],14),([13,0,0,0,0,18,3],3),([18,0,0,0,0,18,3],14),([26,0,0,0,0,18,3],3),([0,1,0,0,0,18,3],0)]

def group3_13 : List (Word × Fin 32) := [([1,1,0,0,0,18,3],0),([2,1,0,0,0,18,3],0),([3,1,0,0,0,18,3],11),([4,1,0,0,0,18,3],16),([5,1,0,0,0,18,3],16)]

def group3_14 : List (Word × Fin 32) := [([0,2,0,0,0,18,3],0),([1,2,0,0,0,18,3],0),([2,2,0,0,0,18,3],0),([6,2,0,0,0,18,3],11),([7,2,0,0,0,18,3],16)]

def group3_15 : List (Word × Fin 32) := [([8,2,0,0,0,18,3],16)]

def focus3 : List (Word × Fin 32) := group3_0 ++ group3_1 ++ group3_2 ++ group3_3 ++ group3_4 ++ group3_5 ++ group3_6 ++ group3_7 ++ group3_8 ++ group3_9 ++ group3_10 ++ group3_11 ++ group3_12 ++ group3_13 ++ group3_14 ++ group3_15

def group4_0 : List (Word × Fin 32) := [([0,0,0,0,9,12,4],21),([1,0,0,0,9,12,4],19)]

def group4_1 : List (Word × Fin 32) := [([2,0,0,0,9,12,4],19),([9,0,0,0,9,12,4],13),([13,0,0,0,9,12,4],2),([18,0,0,0,9,12,4],13),([26,0,0,0,9,12,4],2)]

def group4_2 : List (Word × Fin 32) := [([4,10,12,4,10,12,4],1)]

def focus4 : List (Word × Fin 32) := group4_0 ++ group4_1 ++ group4_2

def group5_0 : List (Word × Fin 32) := [([0,0,0,0,18,15,5],21),([1,0,0,0,18,15,5],19)]

def group5_1 : List (Word × Fin 32) := [([2,0,0,0,18,15,5],19),([9,0,0,0,18,15,5],13),([13,0,0,0,18,15,5],2),([18,0,0,0,18,15,5],13),([26,0,0,0,18,15,5],2)]

def group5_2 : List (Word × Fin 32) := [([5,19,15,5,19,15,5],1)]

def focus5 : List (Word × Fin 32) := group5_0 ++ group5_1 ++ group5_2

def group6_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,6],23),([1,0,0,0,0,0,6],19)]

def group6_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,6],19),([9,0,0,0,0,0,6],14),([13,0,0,0,0,0,6],3),([18,0,0,0,0,0,6],14),([26,0,0,0,0,0,6],3)]

def group6_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,6],0),([1,1,0,0,0,0,6],0),([2,1,0,0,0,0,6],0),([3,1,0,0,0,0,6],11),([4,1,0,0,0,0,6],16)]

def group6_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,6],16),([0,2,0,0,0,0,6],0),([1,2,0,0,0,0,6],0),([2,2,0,0,0,0,6],0),([6,2,0,0,0,0,6],11)]

def group6_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,6],16),([8,2,0,0,0,0,6],16),([9,3,1,0,0,0,6],0),([18,6,2,0,0,0,6],0),([0,0,0,0,0,9,6],23)]

def group6_5 : List (Word × Fin 32) := [([1,0,0,0,0,9,6],19),([2,0,0,0,0,9,6],19)]

def group6_6 : List (Word × Fin 32) := [([9,0,0,0,0,9,6],14),([13,0,0,0,0,9,6],3),([18,0,0,0,0,9,6],14),([26,0,0,0,0,9,6],3),([0,1,0,0,0,9,6],0)]

def group6_7 : List (Word × Fin 32) := [([1,1,0,0,0,9,6],0),([2,1,0,0,0,9,6],0),([3,1,0,0,0,9,6],11),([4,1,0,0,0,9,6],16),([5,1,0,0,0,9,6],16)]

def group6_8 : List (Word × Fin 32) := [([0,2,0,0,0,9,6],0),([1,2,0,0,0,9,6],0),([2,2,0,0,0,9,6],0),([6,2,0,0,0,9,6],11),([7,2,0,0,0,9,6],16)]

def group6_9 : List (Word × Fin 32) := [([8,2,0,0,0,9,6],16),([0,0,0,0,0,18,6],23)]

def group6_10 : List (Word × Fin 32) := [([1,0,0,0,0,18,6],19),([2,0,0,0,0,18,6],19)]

def group6_11 : List (Word × Fin 32) := [([9,0,0,0,0,18,6],14),([13,0,0,0,0,18,6],3),([18,0,0,0,0,18,6],14),([26,0,0,0,0,18,6],3),([0,1,0,0,0,18,6],0)]

def group6_12 : List (Word × Fin 32) := [([1,1,0,0,0,18,6],0),([2,1,0,0,0,18,6],0),([3,1,0,0,0,18,6],11),([4,1,0,0,0,18,6],16),([5,1,0,0,0,18,6],16)]

def group6_13 : List (Word × Fin 32) := [([0,2,0,0,0,18,6],0),([1,2,0,0,0,18,6],0),([2,2,0,0,0,18,6],0),([6,2,0,0,0,18,6],11),([7,2,0,0,0,18,6],16)]

def group6_14 : List (Word × Fin 32) := [([8,2,0,0,0,18,6],16),([0,0,9,3,1,18,6],8),([3,1,9,3,1,18,6],7),([6,2,9,3,1,18,6],7),([0,0,18,6,2,18,6],8)]

def group6_15 : List (Word × Fin 32) := [([3,1,18,6,2,18,6],7),([6,2,18,6,2,18,6],7)]

def focus6 : List (Word × Fin 32) := group6_0 ++ group6_1 ++ group6_2 ++ group6_3 ++ group6_4 ++ group6_5 ++ group6_6 ++ group6_7 ++ group6_8 ++ group6_9 ++ group6_10 ++ group6_11 ++ group6_12 ++ group6_13 ++ group6_14 ++ group6_15

def group7_0 : List (Word × Fin 32) := [([0,0,0,0,9,21,7],21),([1,0,0,0,9,21,7],19)]

def group7_1 : List (Word × Fin 32) := [([2,0,0,0,9,21,7],19),([9,0,0,0,9,21,7],13),([13,0,0,0,9,21,7],2),([18,0,0,0,9,21,7],13),([26,0,0,0,9,21,7],2)]

def group7_2 : List (Word × Fin 32) := [([7,11,21,7,11,21,7],1)]

def focus7 : List (Word × Fin 32) := group7_0 ++ group7_1 ++ group7_2

def group8_0 : List (Word × Fin 32) := [([0,0,0,0,18,24,8],21),([1,0,0,0,18,24,8],19)]

def group8_1 : List (Word × Fin 32) := [([2,0,0,0,18,24,8],19),([9,0,0,0,18,24,8],13),([13,0,0,0,18,24,8],2),([18,0,0,0,18,24,8],13),([26,0,0,0,18,24,8],2)]

def group8_2 : List (Word × Fin 32) := [([8,20,24,8,20,24,8],1)]

def focus8 : List (Word × Fin 32) := group8_0 ++ group8_1 ++ group8_2

def group9_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,9],25),([1,0,0,0,0,0,9],24)]

def group9_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,9],24),([9,0,0,0,0,0,9],15),([13,0,0,0,0,0,9],6),([18,0,0,0,0,0,9],15),([26,0,0,0,0,0,9],6)]

def group9_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,9],0),([1,1,0,0,0,0,9],0),([2,1,0,0,0,0,9],0),([3,1,0,0,0,0,9],11),([4,1,0,0,0,0,9],16)]

def group9_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,9],16),([0,2,0,0,0,0,9],0),([1,2,0,0,0,0,9],0),([2,2,0,0,0,0,9],0),([6,2,0,0,0,0,9],11)]

def group9_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,9],16),([8,2,0,0,0,0,9],16),([9,3,1,0,0,0,9],17),([18,6,2,0,0,0,9],17),([0,0,0,9,3,1,9],18)]

def group9_5 : List (Word × Fin 32) := [([9,3,1,9,3,1,9],17),([18,6,2,9,3,1,9],17),([0,0,0,18,6,2,9],18),([9,3,1,18,6,2,9],17),([18,6,2,18,6,2,9],17)]

def group9_6 : List (Word × Fin 32) := [([0,0,0,0,0,9,9],25),([1,0,0,0,0,9,9],24)]

def group9_7 : List (Word × Fin 32) := [([2,0,0,0,0,9,9],24),([9,0,0,0,0,9,9],15),([13,0,0,0,0,9,9],6),([18,0,0,0,0,9,9],15),([26,0,0,0,0,9,9],6)]

def group9_8 : List (Word × Fin 32) := [([0,1,0,0,0,9,9],0),([1,1,0,0,0,9,9],0),([2,1,0,0,0,9,9],0),([3,1,0,0,0,9,9],11),([4,1,0,0,0,9,9],16)]

def group9_9 : List (Word × Fin 32) := [([5,1,0,0,0,9,9],16),([0,2,0,0,0,9,9],0),([1,2,0,0,0,9,9],0),([2,2,0,0,0,9,9],0),([6,2,0,0,0,9,9],11)]

def group9_10 : List (Word × Fin 32) := [([7,2,0,0,0,9,9],16),([8,2,0,0,0,9,9],16),([9,9,9,9,9,9,9],9),([0,0,0,0,0,18,9],25)]

def group9_11 : List (Word × Fin 32) := [([1,0,0,0,0,18,9],24),([2,0,0,0,0,18,9],24)]

def group9_12 : List (Word × Fin 32) := [([9,0,0,0,0,18,9],15),([13,0,0,0,0,18,9],6),([18,0,0,0,0,18,9],15),([26,0,0,0,0,18,9],6),([0,1,0,0,0,18,9],0)]

def group9_13 : List (Word × Fin 32) := [([1,1,0,0,0,18,9],0),([2,1,0,0,0,18,9],0),([3,1,0,0,0,18,9],11),([4,1,0,0,0,18,9],16),([5,1,0,0,0,18,9],16)]

def group9_14 : List (Word × Fin 32) := [([0,2,0,0,0,18,9],0),([1,2,0,0,0,18,9],0),([2,2,0,0,0,18,9],0),([6,2,0,0,0,18,9],11),([7,2,0,0,0,18,9],16)]

def group9_15 : List (Word × Fin 32) := [([8,2,0,0,0,18,9],16)]

def focus9 : List (Word × Fin 32) := group9_0 ++ group9_1 ++ group9_2 ++ group9_3 ++ group9_4 ++ group9_5 ++ group9_6 ++ group9_7 ++ group9_8 ++ group9_9 ++ group9_10 ++ group9_11 ++ group9_12 ++ group9_13 ++ group9_14 ++ group9_15

def group10_0 : List (Word × Fin 32) := [([0,0,0,0,0,3,10],0),([1,0,0,0,0,3,10],0),([2,0,0,0,0,3,10],0),([9,0,0,0,0,3,10],0),([13,0,0,0,0,3,10],0)]

def group10_1 : List (Word × Fin 32) := [([18,0,0,0,0,3,10],0),([26,0,0,0,0,3,10],0),([0,1,0,0,0,3,10],0),([1,1,0,0,0,3,10],0),([2,1,0,0,0,3,10],0)]

def group10_2 : List (Word × Fin 32) := [([3,1,0,0,0,3,10],0),([4,1,0,0,0,3,10],0),([5,1,0,0,0,3,10],0),([0,2,0,0,0,3,10],0),([1,2,0,0,0,3,10],0)]

def group10_3 : List (Word × Fin 32) := [([2,2,0,0,0,3,10],0),([6,2,0,0,0,3,10],0),([7,2,0,0,0,3,10],0),([8,2,0,0,0,3,10],0),([0,0,0,0,9,3,10],21)]

def group10_4 : List (Word × Fin 32) := [([1,0,0,0,9,3,10],19),([2,0,0,0,9,3,10],19)]

def group10_5 : List (Word × Fin 32) := [([9,0,0,0,9,3,10],13),([13,0,0,0,9,3,10],2),([18,0,0,0,9,3,10],13),([26,0,0,0,9,3,10],2),([10,12,4,10,12,4,10],1)]

def focus10 : List (Word × Fin 32) := group10_0 ++ group10_1 ++ group10_2 ++ group10_3 ++ group10_4 ++ group10_5

def group11_0 : List (Word × Fin 32) := [([0,0,0,0,18,6,11],21),([1,0,0,0,18,6,11],19)]

def group11_1 : List (Word × Fin 32) := [([2,0,0,0,18,6,11],19),([9,0,0,0,18,6,11],13),([13,0,0,0,18,6,11],2),([18,0,0,0,18,6,11],13),([26,0,0,0,18,6,11],2)]

def group11_2 : List (Word × Fin 32) := [([11,21,7,11,21,7,11],1)]

def focus11 : List (Word × Fin 32) := group11_0 ++ group11_1 ++ group11_2

def group12_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,12],23),([1,0,0,0,0,0,12],19)]

def group12_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,12],19),([9,0,0,0,0,0,12],14),([13,0,0,0,0,0,12],3),([18,0,0,0,0,0,12],14),([26,0,0,0,0,0,12],3)]

def group12_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,12],0),([1,1,0,0,0,0,12],0),([2,1,0,0,0,0,12],0),([3,1,0,0,0,0,12],11),([4,1,0,0,0,0,12],16)]

def group12_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,12],16),([0,2,0,0,0,0,12],0),([1,2,0,0,0,0,12],0),([2,2,0,0,0,0,12],0),([6,2,0,0,0,0,12],11)]

def group12_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,12],16),([8,2,0,0,0,0,12],16),([9,3,1,0,0,0,12],0),([18,6,2,0,0,0,12],0),([0,0,0,0,0,9,12],23)]

def group12_5 : List (Word × Fin 32) := [([1,0,0,0,0,9,12],19),([2,0,0,0,0,9,12],19)]

def group12_6 : List (Word × Fin 32) := [([9,0,0,0,0,9,12],14),([13,0,0,0,0,9,12],3),([18,0,0,0,0,9,12],14),([26,0,0,0,0,9,12],3),([0,1,0,0,0,9,12],0)]

def group12_7 : List (Word × Fin 32) := [([1,1,0,0,0,9,12],0),([2,1,0,0,0,9,12],0),([3,1,0,0,0,9,12],11),([4,1,0,0,0,9,12],16),([5,1,0,0,0,9,12],16)]

def group12_8 : List (Word × Fin 32) := [([0,2,0,0,0,9,12],0),([1,2,0,0,0,9,12],0),([2,2,0,0,0,9,12],0),([6,2,0,0,0,9,12],11),([7,2,0,0,0,9,12],16)]

def group12_9 : List (Word × Fin 32) := [([8,2,0,0,0,9,12],16),([12,4,10,12,4,10,12],1),([0,0,0,0,0,18,12],23)]

def group12_10 : List (Word × Fin 32) := [([1,0,0,0,0,18,12],19),([2,0,0,0,0,18,12],19)]

def group12_11 : List (Word × Fin 32) := [([9,0,0,0,0,18,12],14),([13,0,0,0,0,18,12],3),([18,0,0,0,0,18,12],14),([26,0,0,0,0,18,12],3),([0,1,0,0,0,18,12],0)]

def group12_12 : List (Word × Fin 32) := [([1,1,0,0,0,18,12],0),([2,1,0,0,0,18,12],0),([3,1,0,0,0,18,12],11),([4,1,0,0,0,18,12],16),([5,1,0,0,0,18,12],16)]

def group12_13 : List (Word × Fin 32) := [([0,2,0,0,0,18,12],0),([1,2,0,0,0,18,12],0),([2,2,0,0,0,18,12],0),([6,2,0,0,0,18,12],11),([7,2,0,0,0,18,12],16)]

def group12_14 : List (Word × Fin 32) := [([8,2,0,0,0,18,12],16)]

def focus12 : List (Word × Fin 32) := group12_0 ++ group12_1 ++ group12_2 ++ group12_3 ++ group12_4 ++ group12_5 ++ group12_6 ++ group12_7 ++ group12_8 ++ group12_9 ++ group12_10 ++ group12_11 ++ group12_12 ++ group12_13 ++ group12_14

def group13_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,13],22),([1,0,0,0,0,0,13],20)]

def group13_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,13],20),([9,0,0,0,0,0,13],12),([13,0,0,0,0,0,13],1),([18,0,0,0,0,0,13],12),([26,0,0,0,0,0,13],1)]

def group13_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,13],0),([1,1,0,0,0,0,13],0),([2,1,0,0,0,0,13],0),([3,1,0,0,0,0,13],16),([4,1,0,0,0,0,13],16)]

def group13_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,13],16),([0,2,0,0,0,0,13],0),([1,2,0,0,0,0,13],0),([2,2,0,0,0,0,13],0),([6,2,0,0,0,0,13],16)]

def group13_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,13],16),([8,2,0,0,0,0,13],16),([9,3,1,0,0,0,13],0),([18,6,2,0,0,0,13],0),([0,0,0,0,9,12,13],21)]

def group13_5 : List (Word × Fin 32) := [([1,0,0,0,9,12,13],19),([2,0,0,0,9,12,13],19)]

def group13_6 : List (Word × Fin 32) := [([9,0,0,0,9,12,13],13),([13,0,0,0,9,12,13],2),([18,0,0,0,9,12,13],13),([26,0,0,0,9,12,13],2),([13,13,13,13,13,13,13],1)]

def focus13 : List (Word × Fin 32) := group13_0 ++ group13_1 ++ group13_2 ++ group13_3 ++ group13_4 ++ group13_5 ++ group13_6

def group14_0 : List (Word × Fin 32) := [([0,0,0,0,18,15,14],21),([1,0,0,0,18,15,14],19)]

def group14_1 : List (Word × Fin 32) := [([2,0,0,0,18,15,14],19),([9,0,0,0,18,15,14],13),([13,0,0,0,18,15,14],2),([18,0,0,0,18,15,14],13),([26,0,0,0,18,15,14],2)]

def group14_2 : List (Word × Fin 32) := [([14,22,16,14,22,16,14],1)]

def focus14 : List (Word × Fin 32) := group14_0 ++ group14_1 ++ group14_2

def group15_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,15],23),([1,0,0,0,0,0,15],19)]

def group15_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,15],19),([9,0,0,0,0,0,15],14),([13,0,0,0,0,0,15],3),([18,0,0,0,0,0,15],14),([26,0,0,0,0,0,15],3)]

def group15_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,15],0),([1,1,0,0,0,0,15],0),([2,1,0,0,0,0,15],0),([3,1,0,0,0,0,15],11),([4,1,0,0,0,0,15],16)]

def group15_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,15],16),([0,2,0,0,0,0,15],0),([1,2,0,0,0,0,15],0),([2,2,0,0,0,0,15],0),([6,2,0,0,0,0,15],11)]

def group15_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,15],16),([8,2,0,0,0,0,15],16),([9,3,1,0,0,0,15],0),([18,6,2,0,0,0,15],0),([0,0,0,0,0,9,15],23)]

def group15_5 : List (Word × Fin 32) := [([1,0,0,0,0,9,15],19),([2,0,0,0,0,9,15],19)]

def group15_6 : List (Word × Fin 32) := [([9,0,0,0,0,9,15],14),([13,0,0,0,0,9,15],3),([18,0,0,0,0,9,15],14),([26,0,0,0,0,9,15],3),([0,1,0,0,0,9,15],0)]

def group15_7 : List (Word × Fin 32) := [([1,1,0,0,0,9,15],0),([2,1,0,0,0,9,15],0),([3,1,0,0,0,9,15],11),([4,1,0,0,0,9,15],16),([5,1,0,0,0,9,15],16)]

def group15_8 : List (Word × Fin 32) := [([0,2,0,0,0,9,15],0),([1,2,0,0,0,9,15],0),([2,2,0,0,0,9,15],0),([6,2,0,0,0,9,15],11),([7,2,0,0,0,9,15],16)]

def group15_9 : List (Word × Fin 32) := [([8,2,0,0,0,9,15],16),([0,0,0,0,0,18,15],23)]

def group15_10 : List (Word × Fin 32) := [([1,0,0,0,0,18,15],19),([2,0,0,0,0,18,15],19)]

def group15_11 : List (Word × Fin 32) := [([9,0,0,0,0,18,15],14),([13,0,0,0,0,18,15],3),([18,0,0,0,0,18,15],14),([26,0,0,0,0,18,15],3),([0,1,0,0,0,18,15],0)]

def group15_12 : List (Word × Fin 32) := [([1,1,0,0,0,18,15],0),([2,1,0,0,0,18,15],0),([3,1,0,0,0,18,15],11),([4,1,0,0,0,18,15],16),([5,1,0,0,0,18,15],16)]

def group15_13 : List (Word × Fin 32) := [([0,2,0,0,0,18,15],0),([1,2,0,0,0,18,15],0),([2,2,0,0,0,18,15],0),([6,2,0,0,0,18,15],11),([7,2,0,0,0,18,15],16)]

def group15_14 : List (Word × Fin 32) := [([8,2,0,0,0,18,15],16),([15,5,19,15,5,19,15],1)]

def focus15 : List (Word × Fin 32) := group15_0 ++ group15_1 ++ group15_2 ++ group15_3 ++ group15_4 ++ group15_5 ++ group15_6 ++ group15_7 ++ group15_8 ++ group15_9 ++ group15_10 ++ group15_11 ++ group15_12 ++ group15_13 ++ group15_14

def group16_0 : List (Word × Fin 32) := [([0,0,0,0,9,21,16],21),([1,0,0,0,9,21,16],19)]

def group16_1 : List (Word × Fin 32) := [([2,0,0,0,9,21,16],19),([9,0,0,0,9,21,16],13),([13,0,0,0,9,21,16],2),([18,0,0,0,9,21,16],13),([26,0,0,0,9,21,16],2)]

def group16_2 : List (Word × Fin 32) := [([16,14,22,16,14,22,16],1)]

def focus16 : List (Word × Fin 32) := group16_0 ++ group16_1 ++ group16_2

def group17_0 : List (Word × Fin 32) := [([0,0,0,0,18,24,17],21),([1,0,0,0,18,24,17],19)]

def group17_1 : List (Word × Fin 32) := [([2,0,0,0,18,24,17],19),([9,0,0,0,18,24,17],13),([13,0,0,0,18,24,17],2),([18,0,0,0,18,24,17],13),([26,0,0,0,18,24,17],2)]

def group17_2 : List (Word × Fin 32) := [([17,23,25,17,23,25,17],1)]

def focus17 : List (Word × Fin 32) := group17_0 ++ group17_1 ++ group17_2

def group18_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,18],25),([1,0,0,0,0,0,18],24)]

def group18_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,18],24),([9,0,0,0,0,0,18],15),([13,0,0,0,0,0,18],6),([18,0,0,0,0,0,18],15),([26,0,0,0,0,0,18],6)]

def group18_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,18],0),([1,1,0,0,0,0,18],0),([2,1,0,0,0,0,18],0),([3,1,0,0,0,0,18],11),([4,1,0,0,0,0,18],16)]

def group18_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,18],16),([0,2,0,0,0,0,18],0),([1,2,0,0,0,0,18],0),([2,2,0,0,0,0,18],0),([6,2,0,0,0,0,18],11)]

def group18_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,18],16),([8,2,0,0,0,0,18],16),([9,3,1,0,0,0,18],17),([18,6,2,0,0,0,18],17),([0,0,0,9,3,1,18],18)]

def group18_5 : List (Word × Fin 32) := [([9,3,1,9,3,1,18],17),([18,6,2,9,3,1,18],17),([0,0,0,18,6,2,18],18),([9,3,1,18,6,2,18],17),([18,6,2,18,6,2,18],17)]

def group18_6 : List (Word × Fin 32) := [([0,0,0,0,0,9,18],25),([1,0,0,0,0,9,18],24)]

def group18_7 : List (Word × Fin 32) := [([2,0,0,0,0,9,18],24),([9,0,0,0,0,9,18],15),([13,0,0,0,0,9,18],6),([18,0,0,0,0,9,18],15),([26,0,0,0,0,9,18],6)]

def group18_8 : List (Word × Fin 32) := [([0,1,0,0,0,9,18],0),([1,1,0,0,0,9,18],0),([2,1,0,0,0,9,18],0),([3,1,0,0,0,9,18],11),([4,1,0,0,0,9,18],16)]

def group18_9 : List (Word × Fin 32) := [([5,1,0,0,0,9,18],16),([0,2,0,0,0,9,18],0),([1,2,0,0,0,9,18],0),([2,2,0,0,0,9,18],0),([6,2,0,0,0,9,18],11)]

def group18_10 : List (Word × Fin 32) := [([7,2,0,0,0,9,18],16),([8,2,0,0,0,9,18],16),([0,0,0,0,0,18,18],25)]

def group18_11 : List (Word × Fin 32) := [([1,0,0,0,0,18,18],24),([2,0,0,0,0,18,18],24)]

def group18_12 : List (Word × Fin 32) := [([9,0,0,0,0,18,18],15),([13,0,0,0,0,18,18],6),([18,0,0,0,0,18,18],15),([26,0,0,0,0,18,18],6),([0,1,0,0,0,18,18],0)]

def group18_13 : List (Word × Fin 32) := [([1,1,0,0,0,18,18],0),([2,1,0,0,0,18,18],0),([3,1,0,0,0,18,18],11),([4,1,0,0,0,18,18],16),([5,1,0,0,0,18,18],16)]

def group18_14 : List (Word × Fin 32) := [([0,2,0,0,0,18,18],0),([1,2,0,0,0,18,18],0),([2,2,0,0,0,18,18],0),([6,2,0,0,0,18,18],11),([7,2,0,0,0,18,18],16)]

def group18_15 : List (Word × Fin 32) := [([8,2,0,0,0,18,18],16),([18,18,18,18,18,18,18],9)]

def focus18 : List (Word × Fin 32) := group18_0 ++ group18_1 ++ group18_2 ++ group18_3 ++ group18_4 ++ group18_5 ++ group18_6 ++ group18_7 ++ group18_8 ++ group18_9 ++ group18_10 ++ group18_11 ++ group18_12 ++ group18_13 ++ group18_14 ++ group18_15

def group19_0 : List (Word × Fin 32) := [([0,0,0,0,9,3,19],21),([1,0,0,0,9,3,19],19)]

def group19_1 : List (Word × Fin 32) := [([2,0,0,0,9,3,19],19),([9,0,0,0,9,3,19],13),([13,0,0,0,9,3,19],2),([18,0,0,0,9,3,19],13),([26,0,0,0,9,3,19],2)]

def group19_2 : List (Word × Fin 32) := [([19,15,5,19,15,5,19],1)]

def focus19 : List (Word × Fin 32) := group19_0 ++ group19_1 ++ group19_2

def group20_0 : List (Word × Fin 32) := [([0,0,0,0,0,6,20],0),([1,0,0,0,0,6,20],0),([2,0,0,0,0,6,20],0),([9,0,0,0,0,6,20],0),([13,0,0,0,0,6,20],0)]

def group20_1 : List (Word × Fin 32) := [([18,0,0,0,0,6,20],0),([26,0,0,0,0,6,20],0),([0,1,0,0,0,6,20],0),([1,1,0,0,0,6,20],0),([2,1,0,0,0,6,20],0)]

def group20_2 : List (Word × Fin 32) := [([3,1,0,0,0,6,20],0),([4,1,0,0,0,6,20],0),([5,1,0,0,0,6,20],0),([0,2,0,0,0,6,20],0),([1,2,0,0,0,6,20],0)]

def group20_3 : List (Word × Fin 32) := [([2,2,0,0,0,6,20],0),([6,2,0,0,0,6,20],0),([7,2,0,0,0,6,20],0),([8,2,0,0,0,6,20],0),([0,0,0,0,18,6,20],21)]

def group20_4 : List (Word × Fin 32) := [([1,0,0,0,18,6,20],19),([2,0,0,0,18,6,20],19)]

def group20_5 : List (Word × Fin 32) := [([9,0,0,0,18,6,20],13),([13,0,0,0,18,6,20],2),([18,0,0,0,18,6,20],13),([26,0,0,0,18,6,20],2),([20,24,8,20,24,8,20],1)]

def focus20 : List (Word × Fin 32) := group20_0 ++ group20_1 ++ group20_2 ++ group20_3 ++ group20_4 ++ group20_5

def group21_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,21],23),([1,0,0,0,0,0,21],19)]

def group21_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,21],19),([9,0,0,0,0,0,21],14),([13,0,0,0,0,0,21],3),([18,0,0,0,0,0,21],14),([26,0,0,0,0,0,21],3)]

def group21_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,21],0),([1,1,0,0,0,0,21],0),([2,1,0,0,0,0,21],0),([3,1,0,0,0,0,21],11),([4,1,0,0,0,0,21],16)]

def group21_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,21],16),([0,2,0,0,0,0,21],0),([1,2,0,0,0,0,21],0),([2,2,0,0,0,0,21],0),([6,2,0,0,0,0,21],11)]

def group21_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,21],16),([8,2,0,0,0,0,21],16),([9,3,1,0,0,0,21],0),([18,6,2,0,0,0,21],0),([0,0,0,0,0,9,21],23)]

def group21_5 : List (Word × Fin 32) := [([1,0,0,0,0,9,21],19),([2,0,0,0,0,9,21],19)]

def group21_6 : List (Word × Fin 32) := [([9,0,0,0,0,9,21],14),([13,0,0,0,0,9,21],3),([18,0,0,0,0,9,21],14),([26,0,0,0,0,9,21],3),([0,1,0,0,0,9,21],0)]

def group21_7 : List (Word × Fin 32) := [([1,1,0,0,0,9,21],0),([2,1,0,0,0,9,21],0),([3,1,0,0,0,9,21],11),([4,1,0,0,0,9,21],16),([5,1,0,0,0,9,21],16)]

def group21_8 : List (Word × Fin 32) := [([0,2,0,0,0,9,21],0),([1,2,0,0,0,9,21],0),([2,2,0,0,0,9,21],0),([6,2,0,0,0,9,21],11),([7,2,0,0,0,9,21],16)]

def group21_9 : List (Word × Fin 32) := [([8,2,0,0,0,9,21],16),([21,7,11,21,7,11,21],1),([0,0,0,0,0,18,21],23)]

def group21_10 : List (Word × Fin 32) := [([1,0,0,0,0,18,21],19),([2,0,0,0,0,18,21],19)]

def group21_11 : List (Word × Fin 32) := [([9,0,0,0,0,18,21],14),([13,0,0,0,0,18,21],3),([18,0,0,0,0,18,21],14),([26,0,0,0,0,18,21],3),([0,1,0,0,0,18,21],0)]

def group21_12 : List (Word × Fin 32) := [([1,1,0,0,0,18,21],0),([2,1,0,0,0,18,21],0),([3,1,0,0,0,18,21],11),([4,1,0,0,0,18,21],16),([5,1,0,0,0,18,21],16)]

def group21_13 : List (Word × Fin 32) := [([0,2,0,0,0,18,21],0),([1,2,0,0,0,18,21],0),([2,2,0,0,0,18,21],0),([6,2,0,0,0,18,21],11),([7,2,0,0,0,18,21],16)]

def group21_14 : List (Word × Fin 32) := [([8,2,0,0,0,18,21],16)]

def focus21 : List (Word × Fin 32) := group21_0 ++ group21_1 ++ group21_2 ++ group21_3 ++ group21_4 ++ group21_5 ++ group21_6 ++ group21_7 ++ group21_8 ++ group21_9 ++ group21_10 ++ group21_11 ++ group21_12 ++ group21_13 ++ group21_14

def group22_0 : List (Word × Fin 32) := [([0,0,0,0,9,12,22],21),([1,0,0,0,9,12,22],19)]

def group22_1 : List (Word × Fin 32) := [([2,0,0,0,9,12,22],19),([9,0,0,0,9,12,22],13),([13,0,0,0,9,12,22],2),([18,0,0,0,9,12,22],13),([26,0,0,0,9,12,22],2)]

def group22_2 : List (Word × Fin 32) := [([22,16,14,22,16,14,22],1)]

def focus22 : List (Word × Fin 32) := group22_0 ++ group22_1 ++ group22_2

def group23_0 : List (Word × Fin 32) := [([0,0,0,0,18,15,23],21),([1,0,0,0,18,15,23],19)]

def group23_1 : List (Word × Fin 32) := [([2,0,0,0,18,15,23],19),([9,0,0,0,18,15,23],13),([13,0,0,0,18,15,23],2),([18,0,0,0,18,15,23],13),([26,0,0,0,18,15,23],2)]

def group23_2 : List (Word × Fin 32) := [([23,25,17,23,25,17,23],1)]

def focus23 : List (Word × Fin 32) := group23_0 ++ group23_1 ++ group23_2

def group24_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,24],23),([1,0,0,0,0,0,24],19)]

def group24_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,24],19),([9,0,0,0,0,0,24],14),([13,0,0,0,0,0,24],3),([18,0,0,0,0,0,24],14),([26,0,0,0,0,0,24],3)]

def group24_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,24],0),([1,1,0,0,0,0,24],0),([2,1,0,0,0,0,24],0),([3,1,0,0,0,0,24],11),([4,1,0,0,0,0,24],16)]

def group24_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,24],16),([0,2,0,0,0,0,24],0),([1,2,0,0,0,0,24],0),([2,2,0,0,0,0,24],0),([6,2,0,0,0,0,24],11)]

def group24_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,24],16),([8,2,0,0,0,0,24],16),([9,3,1,0,0,0,24],0),([18,6,2,0,0,0,24],0),([0,0,0,0,0,9,24],23)]

def group24_5 : List (Word × Fin 32) := [([1,0,0,0,0,9,24],19),([2,0,0,0,0,9,24],19)]

def group24_6 : List (Word × Fin 32) := [([9,0,0,0,0,9,24],14),([13,0,0,0,0,9,24],3),([18,0,0,0,0,9,24],14),([26,0,0,0,0,9,24],3),([0,1,0,0,0,9,24],0)]

def group24_7 : List (Word × Fin 32) := [([1,1,0,0,0,9,24],0),([2,1,0,0,0,9,24],0),([3,1,0,0,0,9,24],11),([4,1,0,0,0,9,24],16),([5,1,0,0,0,9,24],16)]

def group24_8 : List (Word × Fin 32) := [([0,2,0,0,0,9,24],0),([1,2,0,0,0,9,24],0),([2,2,0,0,0,9,24],0),([6,2,0,0,0,9,24],11),([7,2,0,0,0,9,24],16)]

def group24_9 : List (Word × Fin 32) := [([8,2,0,0,0,9,24],16),([0,0,0,0,0,18,24],23)]

def group24_10 : List (Word × Fin 32) := [([1,0,0,0,0,18,24],19),([2,0,0,0,0,18,24],19)]

def group24_11 : List (Word × Fin 32) := [([9,0,0,0,0,18,24],14),([13,0,0,0,0,18,24],3),([18,0,0,0,0,18,24],14),([26,0,0,0,0,18,24],3),([0,1,0,0,0,18,24],0)]

def group24_12 : List (Word × Fin 32) := [([1,1,0,0,0,18,24],0),([2,1,0,0,0,18,24],0),([3,1,0,0,0,18,24],11),([4,1,0,0,0,18,24],16),([5,1,0,0,0,18,24],16)]

def group24_13 : List (Word × Fin 32) := [([0,2,0,0,0,18,24],0),([1,2,0,0,0,18,24],0),([2,2,0,0,0,18,24],0),([6,2,0,0,0,18,24],11),([7,2,0,0,0,18,24],16)]

def group24_14 : List (Word × Fin 32) := [([8,2,0,0,0,18,24],16),([24,8,20,24,8,20,24],1)]

def focus24 : List (Word × Fin 32) := group24_0 ++ group24_1 ++ group24_2 ++ group24_3 ++ group24_4 ++ group24_5 ++ group24_6 ++ group24_7 ++ group24_8 ++ group24_9 ++ group24_10 ++ group24_11 ++ group24_12 ++ group24_13 ++ group24_14

def group25_0 : List (Word × Fin 32) := [([0,0,0,0,9,21,25],21),([1,0,0,0,9,21,25],19)]

def group25_1 : List (Word × Fin 32) := [([2,0,0,0,9,21,25],19),([9,0,0,0,9,21,25],13),([13,0,0,0,9,21,25],2),([18,0,0,0,9,21,25],13),([26,0,0,0,9,21,25],2)]

def group25_2 : List (Word × Fin 32) := [([25,17,23,25,17,23,25],1)]

def focus25 : List (Word × Fin 32) := group25_0 ++ group25_1 ++ group25_2

def group26_0 : List (Word × Fin 32) := [([0,0,0,0,0,0,26],22),([1,0,0,0,0,0,26],20)]

def group26_1 : List (Word × Fin 32) := [([2,0,0,0,0,0,26],20),([9,0,0,0,0,0,26],12),([13,0,0,0,0,0,26],1),([18,0,0,0,0,0,26],12),([26,0,0,0,0,0,26],1)]

def group26_2 : List (Word × Fin 32) := [([0,1,0,0,0,0,26],0),([1,1,0,0,0,0,26],0),([2,1,0,0,0,0,26],0),([3,1,0,0,0,0,26],16),([4,1,0,0,0,0,26],16)]

def group26_3 : List (Word × Fin 32) := [([5,1,0,0,0,0,26],16),([0,2,0,0,0,0,26],0),([1,2,0,0,0,0,26],0),([2,2,0,0,0,0,26],0),([6,2,0,0,0,0,26],16)]

def group26_4 : List (Word × Fin 32) := [([7,2,0,0,0,0,26],16),([8,2,0,0,0,0,26],16),([9,3,1,0,0,0,26],0),([18,6,2,0,0,0,26],0),([0,0,0,0,18,24,26],21)]

def group26_5 : List (Word × Fin 32) := [([1,0,0,0,18,24,26],19),([2,0,0,0,18,24,26],19)]

def group26_6 : List (Word × Fin 32) := [([9,0,0,0,18,24,26],13),([13,0,0,0,18,24,26],2),([18,0,0,0,18,24,26],13),([26,0,0,0,18,24,26],2),([26,26,26,26,26,26,26],1)]

def focus26 : List (Word × Fin 32) := group26_0 ++ group26_1 ++ group26_2 ++ group26_3 ++ group26_4 ++ group26_5 ++ group26_6

def focusData (d : Col) : List (Word × Fin 32) := match d.val with
  | 0 => focus0
  | 1 => focus1
  | 2 => focus2
  | 3 => focus3
  | 4 => focus4
  | 5 => focus5
  | 6 => focus6
  | 7 => focus7
  | 8 => focus8
  | 9 => focus9
  | 10 => focus10
  | 11 => focus11
  | 12 => focus12
  | 13 => focus13
  | 14 => focus14
  | 15 => focus15
  | 16 => focus16
  | 17 => focus17
  | 18 => focus18
  | 19 => focus19
  | 20 => focus20
  | 21 => focus21
  | 22 => focus22
  | 23 => focus23
  | 24 => focus24
  | 25 => focus25
  | 26 => focus26
  | _ => []

def focusedWords (d : Col) := (focusData d).map Prod.fst
end A186564.Local

/- Verify the class and the full multiset of successor labels of each listed strip. -/
namespace A186564.Local

private theorem checkedAppend (a b : List (Word × Fin 32))
    (ha : a.all consistent = true) (hb : b.all consistent = true) :
    (a ++ b).all consistent = true := by rw [List.all_append,ha,hb]; rfl

private def ok0Certificate : PLift (focus0.all consistent = true) := by
  constructor
  have ok0_0 : group0_0.all consistent = true := by decide +kernel
  have ok0_1 : group0_1.all consistent = true := by decide +kernel
  have ok0_2 : group0_2.all consistent = true := by decide +kernel
  have ok0_3 : group0_3.all consistent = true := by decide +kernel
  have ok0_4 : group0_4.all consistent = true := by decide +kernel
  have ok0_5 : group0_5.all consistent = true := by decide +kernel
  have ok0_6 : group0_6.all consistent = true := by decide +kernel
  have ok0_7 : group0_7.all consistent = true := by decide +kernel
  have ok0_8 : group0_8.all consistent = true := by decide +kernel
  have ok0_9 : group0_9.all consistent = true := by decide +kernel
  have ok0_10 : group0_10.all consistent = true := by decide +kernel
  have ok0_11 : group0_11.all consistent = true := by decide +kernel
  have ok0_12 : group0_12.all consistent = true := by decide +kernel
  have ok0_13 : group0_13.all consistent = true := by decide +kernel
  have ok0_14 : group0_14.all consistent = true := by decide +kernel
  have ok0_15 : group0_15.all consistent = true := by decide +kernel
  have ok0_16 : group0_16.all consistent = true := by decide +kernel
  have ok0_17 : group0_17.all consistent = true := by decide +kernel
  have ok0_18 : group0_18.all consistent = true := by decide +kernel
  have ok0_19 : group0_19.all consistent = true := by decide +kernel
  have ok0_20 : group0_20.all consistent = true := by decide +kernel
  have ok0_21 : group0_21.all consistent = true := by decide +kernel
  have ok0_22 : group0_22.all consistent = true := by decide +kernel
  have ok0_23 : group0_23.all consistent = true := by decide +kernel
  have ok0_24 : group0_24.all consistent = true := by decide +kernel
  have ok0_25 : group0_25.all consistent = true := by decide +kernel
  have ok0_26 : group0_26.all consistent = true := by decide +kernel
  have ok0_27 : group0_27.all consistent = true := by decide +kernel
  unfold focus0
  exact checkedAppend group0_0 _ ok0_0 (checkedAppend group0_1 _ ok0_1 (checkedAppend group0_2 _ ok0_2 (checkedAppend group0_3 _ ok0_3 (checkedAppend group0_4 _ ok0_4 (checkedAppend group0_5 _ ok0_5 (checkedAppend group0_6 _ ok0_6 (checkedAppend group0_7 _ ok0_7 (checkedAppend group0_8 _ ok0_8 (checkedAppend group0_9 _ ok0_9 (checkedAppend group0_10 _ ok0_10 (checkedAppend group0_11 _ ok0_11 (checkedAppend group0_12 _ ok0_12 (checkedAppend group0_13 _ ok0_13 (checkedAppend group0_14 _ ok0_14 (checkedAppend group0_15 _ ok0_15 (checkedAppend group0_16 _ ok0_16 (checkedAppend group0_17 _ ok0_17 (checkedAppend group0_18 _ ok0_18 (checkedAppend group0_19 _ ok0_19 (checkedAppend group0_20 _ ok0_20 (checkedAppend group0_21 _ ok0_21 (checkedAppend group0_22 _ ok0_22 (checkedAppend group0_23 _ ok0_23 (checkedAppend group0_24 _ ok0_24 (checkedAppend group0_25 _ ok0_25 (checkedAppend group0_26 _ ok0_26 (ok0_27)))))))))))))))))))))))))))

private theorem ok0 : focus0.all consistent = true := ok0Certificate.down

private def ok1Certificate : PLift (focus1.all consistent = true) := by
  constructor
  have ok1_0 : group1_0.all consistent = true := by decide +kernel
  have ok1_1 : group1_1.all consistent = true := by decide +kernel
  have ok1_2 : group1_2.all consistent = true := by decide +kernel
  have ok1_3 : group1_3.all consistent = true := by decide +kernel
  unfold focus1
  exact checkedAppend group1_0 _ ok1_0 (checkedAppend group1_1 _ ok1_1 (checkedAppend group1_2 _ ok1_2 (ok1_3)))

private theorem ok1 : focus1.all consistent = true := ok1Certificate.down

private def ok2Certificate : PLift (focus2.all consistent = true) := by
  constructor
  have ok2_0 : group2_0.all consistent = true := by decide +kernel
  have ok2_1 : group2_1.all consistent = true := by decide +kernel
  have ok2_2 : group2_2.all consistent = true := by decide +kernel
  have ok2_3 : group2_3.all consistent = true := by decide +kernel
  unfold focus2
  exact checkedAppend group2_0 _ ok2_0 (checkedAppend group2_1 _ ok2_1 (checkedAppend group2_2 _ ok2_2 (ok2_3)))

private theorem ok2 : focus2.all consistent = true := ok2Certificate.down

private def ok3Certificate : PLift (focus3.all consistent = true) := by
  constructor
  have ok3_0 : group3_0.all consistent = true := by decide +kernel
  have ok3_1 : group3_1.all consistent = true := by decide +kernel
  have ok3_2 : group3_2.all consistent = true := by decide +kernel
  have ok3_3 : group3_3.all consistent = true := by decide +kernel
  have ok3_4 : group3_4.all consistent = true := by decide +kernel
  have ok3_5 : group3_5.all consistent = true := by decide +kernel
  have ok3_6 : group3_6.all consistent = true := by decide +kernel
  have ok3_7 : group3_7.all consistent = true := by decide +kernel
  have ok3_8 : group3_8.all consistent = true := by decide +kernel
  have ok3_9 : group3_9.all consistent = true := by decide +kernel
  have ok3_10 : group3_10.all consistent = true := by decide +kernel
  have ok3_11 : group3_11.all consistent = true := by decide +kernel
  have ok3_12 : group3_12.all consistent = true := by decide +kernel
  have ok3_13 : group3_13.all consistent = true := by decide +kernel
  have ok3_14 : group3_14.all consistent = true := by decide +kernel
  have ok3_15 : group3_15.all consistent = true := by decide +kernel
  unfold focus3
  exact checkedAppend group3_0 _ ok3_0 (checkedAppend group3_1 _ ok3_1 (checkedAppend group3_2 _ ok3_2 (checkedAppend group3_3 _ ok3_3 (checkedAppend group3_4 _ ok3_4 (checkedAppend group3_5 _ ok3_5 (checkedAppend group3_6 _ ok3_6 (checkedAppend group3_7 _ ok3_7 (checkedAppend group3_8 _ ok3_8 (checkedAppend group3_9 _ ok3_9 (checkedAppend group3_10 _ ok3_10 (checkedAppend group3_11 _ ok3_11 (checkedAppend group3_12 _ ok3_12 (checkedAppend group3_13 _ ok3_13 (checkedAppend group3_14 _ ok3_14 (ok3_15)))))))))))))))

private theorem ok3 : focus3.all consistent = true := ok3Certificate.down

private def ok4Certificate : PLift (focus4.all consistent = true) := by
  constructor
  have ok4_0 : group4_0.all consistent = true := by decide +kernel
  have ok4_1 : group4_1.all consistent = true := by decide +kernel
  have ok4_2 : group4_2.all consistent = true := by decide +kernel
  unfold focus4
  exact checkedAppend group4_0 _ ok4_0 (checkedAppend group4_1 _ ok4_1 (ok4_2))

private theorem ok4 : focus4.all consistent = true := ok4Certificate.down

private def ok5Certificate : PLift (focus5.all consistent = true) := by
  constructor
  have ok5_0 : group5_0.all consistent = true := by decide +kernel
  have ok5_1 : group5_1.all consistent = true := by decide +kernel
  have ok5_2 : group5_2.all consistent = true := by decide +kernel
  unfold focus5
  exact checkedAppend group5_0 _ ok5_0 (checkedAppend group5_1 _ ok5_1 (ok5_2))

private theorem ok5 : focus5.all consistent = true := ok5Certificate.down

private def ok6Certificate : PLift (focus6.all consistent = true) := by
  constructor
  have ok6_0 : group6_0.all consistent = true := by decide +kernel
  have ok6_1 : group6_1.all consistent = true := by decide +kernel
  have ok6_2 : group6_2.all consistent = true := by decide +kernel
  have ok6_3 : group6_3.all consistent = true := by decide +kernel
  have ok6_4 : group6_4.all consistent = true := by decide +kernel
  have ok6_5 : group6_5.all consistent = true := by decide +kernel
  have ok6_6 : group6_6.all consistent = true := by decide +kernel
  have ok6_7 : group6_7.all consistent = true := by decide +kernel
  have ok6_8 : group6_8.all consistent = true := by decide +kernel
  have ok6_9 : group6_9.all consistent = true := by decide +kernel
  have ok6_10 : group6_10.all consistent = true := by decide +kernel
  have ok6_11 : group6_11.all consistent = true := by decide +kernel
  have ok6_12 : group6_12.all consistent = true := by decide +kernel
  have ok6_13 : group6_13.all consistent = true := by decide +kernel
  have ok6_14 : group6_14.all consistent = true := by decide +kernel
  have ok6_15 : group6_15.all consistent = true := by decide +kernel
  unfold focus6
  exact checkedAppend group6_0 _ ok6_0 (checkedAppend group6_1 _ ok6_1 (checkedAppend group6_2 _ ok6_2 (checkedAppend group6_3 _ ok6_3 (checkedAppend group6_4 _ ok6_4 (checkedAppend group6_5 _ ok6_5 (checkedAppend group6_6 _ ok6_6 (checkedAppend group6_7 _ ok6_7 (checkedAppend group6_8 _ ok6_8 (checkedAppend group6_9 _ ok6_9 (checkedAppend group6_10 _ ok6_10 (checkedAppend group6_11 _ ok6_11 (checkedAppend group6_12 _ ok6_12 (checkedAppend group6_13 _ ok6_13 (checkedAppend group6_14 _ ok6_14 (ok6_15)))))))))))))))

private theorem ok6 : focus6.all consistent = true := ok6Certificate.down

private def ok7Certificate : PLift (focus7.all consistent = true) := by
  constructor
  have ok7_0 : group7_0.all consistent = true := by decide +kernel
  have ok7_1 : group7_1.all consistent = true := by decide +kernel
  have ok7_2 : group7_2.all consistent = true := by decide +kernel
  unfold focus7
  exact checkedAppend group7_0 _ ok7_0 (checkedAppend group7_1 _ ok7_1 (ok7_2))

private theorem ok7 : focus7.all consistent = true := ok7Certificate.down

private def ok8Certificate : PLift (focus8.all consistent = true) := by
  constructor
  have ok8_0 : group8_0.all consistent = true := by decide +kernel
  have ok8_1 : group8_1.all consistent = true := by decide +kernel
  have ok8_2 : group8_2.all consistent = true := by decide +kernel
  unfold focus8
  exact checkedAppend group8_0 _ ok8_0 (checkedAppend group8_1 _ ok8_1 (ok8_2))

private theorem ok8 : focus8.all consistent = true := ok8Certificate.down

private def ok9Certificate : PLift (focus9.all consistent = true) := by
  constructor
  have ok9_0 : group9_0.all consistent = true := by decide +kernel
  have ok9_1 : group9_1.all consistent = true := by decide +kernel
  have ok9_2 : group9_2.all consistent = true := by decide +kernel
  have ok9_3 : group9_3.all consistent = true := by decide +kernel
  have ok9_4 : group9_4.all consistent = true := by decide +kernel
  have ok9_5 : group9_5.all consistent = true := by decide +kernel
  have ok9_6 : group9_6.all consistent = true := by decide +kernel
  have ok9_7 : group9_7.all consistent = true := by decide +kernel
  have ok9_8 : group9_8.all consistent = true := by decide +kernel
  have ok9_9 : group9_9.all consistent = true := by decide +kernel
  have ok9_10 : group9_10.all consistent = true := by decide +kernel
  have ok9_11 : group9_11.all consistent = true := by decide +kernel
  have ok9_12 : group9_12.all consistent = true := by decide +kernel
  have ok9_13 : group9_13.all consistent = true := by decide +kernel
  have ok9_14 : group9_14.all consistent = true := by decide +kernel
  have ok9_15 : group9_15.all consistent = true := by decide +kernel
  unfold focus9
  exact checkedAppend group9_0 _ ok9_0 (checkedAppend group9_1 _ ok9_1 (checkedAppend group9_2 _ ok9_2 (checkedAppend group9_3 _ ok9_3 (checkedAppend group9_4 _ ok9_4 (checkedAppend group9_5 _ ok9_5 (checkedAppend group9_6 _ ok9_6 (checkedAppend group9_7 _ ok9_7 (checkedAppend group9_8 _ ok9_8 (checkedAppend group9_9 _ ok9_9 (checkedAppend group9_10 _ ok9_10 (checkedAppend group9_11 _ ok9_11 (checkedAppend group9_12 _ ok9_12 (checkedAppend group9_13 _ ok9_13 (checkedAppend group9_14 _ ok9_14 (ok9_15)))))))))))))))

private theorem ok9 : focus9.all consistent = true := ok9Certificate.down

private def ok10Certificate : PLift (focus10.all consistent = true) := by
  constructor
  have ok10_0 : group10_0.all consistent = true := by decide +kernel
  have ok10_1 : group10_1.all consistent = true := by decide +kernel
  have ok10_2 : group10_2.all consistent = true := by decide +kernel
  have ok10_3 : group10_3.all consistent = true := by decide +kernel
  have ok10_4 : group10_4.all consistent = true := by decide +kernel
  have ok10_5 : group10_5.all consistent = true := by decide +kernel
  unfold focus10
  exact checkedAppend group10_0 _ ok10_0 (checkedAppend group10_1 _ ok10_1 (checkedAppend group10_2 _ ok10_2 (checkedAppend group10_3 _ ok10_3 (checkedAppend group10_4 _ ok10_4 (ok10_5)))))

private theorem ok10 : focus10.all consistent = true := ok10Certificate.down

private def ok11Certificate : PLift (focus11.all consistent = true) := by
  constructor
  have ok11_0 : group11_0.all consistent = true := by decide +kernel
  have ok11_1 : group11_1.all consistent = true := by decide +kernel
  have ok11_2 : group11_2.all consistent = true := by decide +kernel
  unfold focus11
  exact checkedAppend group11_0 _ ok11_0 (checkedAppend group11_1 _ ok11_1 (ok11_2))

private theorem ok11 : focus11.all consistent = true := ok11Certificate.down

private def ok12Certificate : PLift (focus12.all consistent = true) := by
  constructor
  have ok12_0 : group12_0.all consistent = true := by decide +kernel
  have ok12_1 : group12_1.all consistent = true := by decide +kernel
  have ok12_2 : group12_2.all consistent = true := by decide +kernel
  have ok12_3 : group12_3.all consistent = true := by decide +kernel
  have ok12_4 : group12_4.all consistent = true := by decide +kernel
  have ok12_5 : group12_5.all consistent = true := by decide +kernel
  have ok12_6 : group12_6.all consistent = true := by decide +kernel
  have ok12_7 : group12_7.all consistent = true := by decide +kernel
  have ok12_8 : group12_8.all consistent = true := by decide +kernel
  have ok12_9 : group12_9.all consistent = true := by decide +kernel
  have ok12_10 : group12_10.all consistent = true := by decide +kernel
  have ok12_11 : group12_11.all consistent = true := by decide +kernel
  have ok12_12 : group12_12.all consistent = true := by decide +kernel
  have ok12_13 : group12_13.all consistent = true := by decide +kernel
  have ok12_14 : group12_14.all consistent = true := by decide +kernel
  unfold focus12
  exact checkedAppend group12_0 _ ok12_0 (checkedAppend group12_1 _ ok12_1 (checkedAppend group12_2 _ ok12_2 (checkedAppend group12_3 _ ok12_3 (checkedAppend group12_4 _ ok12_4 (checkedAppend group12_5 _ ok12_5 (checkedAppend group12_6 _ ok12_6 (checkedAppend group12_7 _ ok12_7 (checkedAppend group12_8 _ ok12_8 (checkedAppend group12_9 _ ok12_9 (checkedAppend group12_10 _ ok12_10 (checkedAppend group12_11 _ ok12_11 (checkedAppend group12_12 _ ok12_12 (checkedAppend group12_13 _ ok12_13 (ok12_14))))))))))))))

private theorem ok12 : focus12.all consistent = true := ok12Certificate.down

private def ok13Certificate : PLift (focus13.all consistent = true) := by
  constructor
  have ok13_0 : group13_0.all consistent = true := by decide +kernel
  have ok13_1 : group13_1.all consistent = true := by decide +kernel
  have ok13_2 : group13_2.all consistent = true := by decide +kernel
  have ok13_3 : group13_3.all consistent = true := by decide +kernel
  have ok13_4 : group13_4.all consistent = true := by decide +kernel
  have ok13_5 : group13_5.all consistent = true := by decide +kernel
  have ok13_6 : group13_6.all consistent = true := by decide +kernel
  unfold focus13
  exact checkedAppend group13_0 _ ok13_0 (checkedAppend group13_1 _ ok13_1 (checkedAppend group13_2 _ ok13_2 (checkedAppend group13_3 _ ok13_3 (checkedAppend group13_4 _ ok13_4 (checkedAppend group13_5 _ ok13_5 (ok13_6))))))

private theorem ok13 : focus13.all consistent = true := ok13Certificate.down

private def ok14Certificate : PLift (focus14.all consistent = true) := by
  constructor
  have ok14_0 : group14_0.all consistent = true := by decide +kernel
  have ok14_1 : group14_1.all consistent = true := by decide +kernel
  have ok14_2 : group14_2.all consistent = true := by decide +kernel
  unfold focus14
  exact checkedAppend group14_0 _ ok14_0 (checkedAppend group14_1 _ ok14_1 (ok14_2))

private theorem ok14 : focus14.all consistent = true := ok14Certificate.down

private def ok15Certificate : PLift (focus15.all consistent = true) := by
  constructor
  have ok15_0 : group15_0.all consistent = true := by decide +kernel
  have ok15_1 : group15_1.all consistent = true := by decide +kernel
  have ok15_2 : group15_2.all consistent = true := by decide +kernel
  have ok15_3 : group15_3.all consistent = true := by decide +kernel
  have ok15_4 : group15_4.all consistent = true := by decide +kernel
  have ok15_5 : group15_5.all consistent = true := by decide +kernel
  have ok15_6 : group15_6.all consistent = true := by decide +kernel
  have ok15_7 : group15_7.all consistent = true := by decide +kernel
  have ok15_8 : group15_8.all consistent = true := by decide +kernel
  have ok15_9 : group15_9.all consistent = true := by decide +kernel
  have ok15_10 : group15_10.all consistent = true := by decide +kernel
  have ok15_11 : group15_11.all consistent = true := by decide +kernel
  have ok15_12 : group15_12.all consistent = true := by decide +kernel
  have ok15_13 : group15_13.all consistent = true := by decide +kernel
  have ok15_14 : group15_14.all consistent = true := by decide +kernel
  unfold focus15
  exact checkedAppend group15_0 _ ok15_0 (checkedAppend group15_1 _ ok15_1 (checkedAppend group15_2 _ ok15_2 (checkedAppend group15_3 _ ok15_3 (checkedAppend group15_4 _ ok15_4 (checkedAppend group15_5 _ ok15_5 (checkedAppend group15_6 _ ok15_6 (checkedAppend group15_7 _ ok15_7 (checkedAppend group15_8 _ ok15_8 (checkedAppend group15_9 _ ok15_9 (checkedAppend group15_10 _ ok15_10 (checkedAppend group15_11 _ ok15_11 (checkedAppend group15_12 _ ok15_12 (checkedAppend group15_13 _ ok15_13 (ok15_14))))))))))))))

private theorem ok15 : focus15.all consistent = true := ok15Certificate.down

private def ok16Certificate : PLift (focus16.all consistent = true) := by
  constructor
  have ok16_0 : group16_0.all consistent = true := by decide +kernel
  have ok16_1 : group16_1.all consistent = true := by decide +kernel
  have ok16_2 : group16_2.all consistent = true := by decide +kernel
  unfold focus16
  exact checkedAppend group16_0 _ ok16_0 (checkedAppend group16_1 _ ok16_1 (ok16_2))

private theorem ok16 : focus16.all consistent = true := ok16Certificate.down

private def ok17Certificate : PLift (focus17.all consistent = true) := by
  constructor
  have ok17_0 : group17_0.all consistent = true := by decide +kernel
  have ok17_1 : group17_1.all consistent = true := by decide +kernel
  have ok17_2 : group17_2.all consistent = true := by decide +kernel
  unfold focus17
  exact checkedAppend group17_0 _ ok17_0 (checkedAppend group17_1 _ ok17_1 (ok17_2))

private theorem ok17 : focus17.all consistent = true := ok17Certificate.down

private def ok18Certificate : PLift (focus18.all consistent = true) := by
  constructor
  have ok18_0 : group18_0.all consistent = true := by decide +kernel
  have ok18_1 : group18_1.all consistent = true := by decide +kernel
  have ok18_2 : group18_2.all consistent = true := by decide +kernel
  have ok18_3 : group18_3.all consistent = true := by decide +kernel
  have ok18_4 : group18_4.all consistent = true := by decide +kernel
  have ok18_5 : group18_5.all consistent = true := by decide +kernel
  have ok18_6 : group18_6.all consistent = true := by decide +kernel
  have ok18_7 : group18_7.all consistent = true := by decide +kernel
  have ok18_8 : group18_8.all consistent = true := by decide +kernel
  have ok18_9 : group18_9.all consistent = true := by decide +kernel
  have ok18_10 : group18_10.all consistent = true := by decide +kernel
  have ok18_11 : group18_11.all consistent = true := by decide +kernel
  have ok18_12 : group18_12.all consistent = true := by decide +kernel
  have ok18_13 : group18_13.all consistent = true := by decide +kernel
  have ok18_14 : group18_14.all consistent = true := by decide +kernel
  have ok18_15 : group18_15.all consistent = true := by decide +kernel
  unfold focus18
  exact checkedAppend group18_0 _ ok18_0 (checkedAppend group18_1 _ ok18_1 (checkedAppend group18_2 _ ok18_2 (checkedAppend group18_3 _ ok18_3 (checkedAppend group18_4 _ ok18_4 (checkedAppend group18_5 _ ok18_5 (checkedAppend group18_6 _ ok18_6 (checkedAppend group18_7 _ ok18_7 (checkedAppend group18_8 _ ok18_8 (checkedAppend group18_9 _ ok18_9 (checkedAppend group18_10 _ ok18_10 (checkedAppend group18_11 _ ok18_11 (checkedAppend group18_12 _ ok18_12 (checkedAppend group18_13 _ ok18_13 (checkedAppend group18_14 _ ok18_14 (ok18_15)))))))))))))))

private theorem ok18 : focus18.all consistent = true := ok18Certificate.down

private def ok19Certificate : PLift (focus19.all consistent = true) := by
  constructor
  have ok19_0 : group19_0.all consistent = true := by decide +kernel
  have ok19_1 : group19_1.all consistent = true := by decide +kernel
  have ok19_2 : group19_2.all consistent = true := by decide +kernel
  unfold focus19
  exact checkedAppend group19_0 _ ok19_0 (checkedAppend group19_1 _ ok19_1 (ok19_2))

private theorem ok19 : focus19.all consistent = true := ok19Certificate.down

private def ok20Certificate : PLift (focus20.all consistent = true) := by
  constructor
  have ok20_0 : group20_0.all consistent = true := by decide +kernel
  have ok20_1 : group20_1.all consistent = true := by decide +kernel
  have ok20_2 : group20_2.all consistent = true := by decide +kernel
  have ok20_3 : group20_3.all consistent = true := by decide +kernel
  have ok20_4 : group20_4.all consistent = true := by decide +kernel
  have ok20_5 : group20_5.all consistent = true := by decide +kernel
  unfold focus20
  exact checkedAppend group20_0 _ ok20_0 (checkedAppend group20_1 _ ok20_1 (checkedAppend group20_2 _ ok20_2 (checkedAppend group20_3 _ ok20_3 (checkedAppend group20_4 _ ok20_4 (ok20_5)))))

private theorem ok20 : focus20.all consistent = true := ok20Certificate.down

private def ok21Certificate : PLift (focus21.all consistent = true) := by
  constructor
  have ok21_0 : group21_0.all consistent = true := by decide +kernel
  have ok21_1 : group21_1.all consistent = true := by decide +kernel
  have ok21_2 : group21_2.all consistent = true := by decide +kernel
  have ok21_3 : group21_3.all consistent = true := by decide +kernel
  have ok21_4 : group21_4.all consistent = true := by decide +kernel
  have ok21_5 : group21_5.all consistent = true := by decide +kernel
  have ok21_6 : group21_6.all consistent = true := by decide +kernel
  have ok21_7 : group21_7.all consistent = true := by decide +kernel
  have ok21_8 : group21_8.all consistent = true := by decide +kernel
  have ok21_9 : group21_9.all consistent = true := by decide +kernel
  have ok21_10 : group21_10.all consistent = true := by decide +kernel
  have ok21_11 : group21_11.all consistent = true := by decide +kernel
  have ok21_12 : group21_12.all consistent = true := by decide +kernel
  have ok21_13 : group21_13.all consistent = true := by decide +kernel
  have ok21_14 : group21_14.all consistent = true := by decide +kernel
  unfold focus21
  exact checkedAppend group21_0 _ ok21_0 (checkedAppend group21_1 _ ok21_1 (checkedAppend group21_2 _ ok21_2 (checkedAppend group21_3 _ ok21_3 (checkedAppend group21_4 _ ok21_4 (checkedAppend group21_5 _ ok21_5 (checkedAppend group21_6 _ ok21_6 (checkedAppend group21_7 _ ok21_7 (checkedAppend group21_8 _ ok21_8 (checkedAppend group21_9 _ ok21_9 (checkedAppend group21_10 _ ok21_10 (checkedAppend group21_11 _ ok21_11 (checkedAppend group21_12 _ ok21_12 (checkedAppend group21_13 _ ok21_13 (ok21_14))))))))))))))

private theorem ok21 : focus21.all consistent = true := ok21Certificate.down

private def ok22Certificate : PLift (focus22.all consistent = true) := by
  constructor
  have ok22_0 : group22_0.all consistent = true := by decide +kernel
  have ok22_1 : group22_1.all consistent = true := by decide +kernel
  have ok22_2 : group22_2.all consistent = true := by decide +kernel
  unfold focus22
  exact checkedAppend group22_0 _ ok22_0 (checkedAppend group22_1 _ ok22_1 (ok22_2))

private theorem ok22 : focus22.all consistent = true := ok22Certificate.down

private def ok23Certificate : PLift (focus23.all consistent = true) := by
  constructor
  have ok23_0 : group23_0.all consistent = true := by decide +kernel
  have ok23_1 : group23_1.all consistent = true := by decide +kernel
  have ok23_2 : group23_2.all consistent = true := by decide +kernel
  unfold focus23
  exact checkedAppend group23_0 _ ok23_0 (checkedAppend group23_1 _ ok23_1 (ok23_2))

private theorem ok23 : focus23.all consistent = true := ok23Certificate.down

private def ok24Certificate : PLift (focus24.all consistent = true) := by
  constructor
  have ok24_0 : group24_0.all consistent = true := by decide +kernel
  have ok24_1 : group24_1.all consistent = true := by decide +kernel
  have ok24_2 : group24_2.all consistent = true := by decide +kernel
  have ok24_3 : group24_3.all consistent = true := by decide +kernel
  have ok24_4 : group24_4.all consistent = true := by decide +kernel
  have ok24_5 : group24_5.all consistent = true := by decide +kernel
  have ok24_6 : group24_6.all consistent = true := by decide +kernel
  have ok24_7 : group24_7.all consistent = true := by decide +kernel
  have ok24_8 : group24_8.all consistent = true := by decide +kernel
  have ok24_9 : group24_9.all consistent = true := by decide +kernel
  have ok24_10 : group24_10.all consistent = true := by decide +kernel
  have ok24_11 : group24_11.all consistent = true := by decide +kernel
  have ok24_12 : group24_12.all consistent = true := by decide +kernel
  have ok24_13 : group24_13.all consistent = true := by decide +kernel
  have ok24_14 : group24_14.all consistent = true := by decide +kernel
  unfold focus24
  exact checkedAppend group24_0 _ ok24_0 (checkedAppend group24_1 _ ok24_1 (checkedAppend group24_2 _ ok24_2 (checkedAppend group24_3 _ ok24_3 (checkedAppend group24_4 _ ok24_4 (checkedAppend group24_5 _ ok24_5 (checkedAppend group24_6 _ ok24_6 (checkedAppend group24_7 _ ok24_7 (checkedAppend group24_8 _ ok24_8 (checkedAppend group24_9 _ ok24_9 (checkedAppend group24_10 _ ok24_10 (checkedAppend group24_11 _ ok24_11 (checkedAppend group24_12 _ ok24_12 (checkedAppend group24_13 _ ok24_13 (ok24_14))))))))))))))

private theorem ok24 : focus24.all consistent = true := ok24Certificate.down

private def ok25Certificate : PLift (focus25.all consistent = true) := by
  constructor
  have ok25_0 : group25_0.all consistent = true := by decide +kernel
  have ok25_1 : group25_1.all consistent = true := by decide +kernel
  have ok25_2 : group25_2.all consistent = true := by decide +kernel
  unfold focus25
  exact checkedAppend group25_0 _ ok25_0 (checkedAppend group25_1 _ ok25_1 (ok25_2))

private theorem ok25 : focus25.all consistent = true := ok25Certificate.down

private def ok26Certificate : PLift (focus26.all consistent = true) := by
  constructor
  have ok26_0 : group26_0.all consistent = true := by decide +kernel
  have ok26_1 : group26_1.all consistent = true := by decide +kernel
  have ok26_2 : group26_2.all consistent = true := by decide +kernel
  have ok26_3 : group26_3.all consistent = true := by decide +kernel
  have ok26_4 : group26_4.all consistent = true := by decide +kernel
  have ok26_5 : group26_5.all consistent = true := by decide +kernel
  have ok26_6 : group26_6.all consistent = true := by decide +kernel
  unfold focus26
  exact checkedAppend group26_0 _ ok26_0 (checkedAppend group26_1 _ ok26_1 (checkedAppend group26_2 _ ok26_2 (checkedAppend group26_3 _ ok26_3 (checkedAppend group26_4 _ ok26_4 (checkedAppend group26_5 _ ok26_5 (ok26_6))))))

private theorem ok26 : focus26.all consistent = true := ok26Certificate.down

theorem focusConsistent (d : Col) : (focusData d).all consistent = true := by
  by_cases h0 : d.val = 0
  · obtain he : d = (0 : Col) := Fin.ext h0
    rw [he]
    exact ok0
  by_cases h1 : d.val = 1
  · obtain he : d = (1 : Col) := Fin.ext h1
    rw [he]
    exact ok1
  by_cases h2 : d.val = 2
  · obtain he : d = (2 : Col) := Fin.ext h2
    rw [he]
    exact ok2
  by_cases h3 : d.val = 3
  · obtain he : d = (3 : Col) := Fin.ext h3
    rw [he]
    exact ok3
  by_cases h4 : d.val = 4
  · obtain he : d = (4 : Col) := Fin.ext h4
    rw [he]
    exact ok4
  by_cases h5 : d.val = 5
  · obtain he : d = (5 : Col) := Fin.ext h5
    rw [he]
    exact ok5
  by_cases h6 : d.val = 6
  · obtain he : d = (6 : Col) := Fin.ext h6
    rw [he]
    exact ok6
  by_cases h7 : d.val = 7
  · obtain he : d = (7 : Col) := Fin.ext h7
    rw [he]
    exact ok7
  by_cases h8 : d.val = 8
  · obtain he : d = (8 : Col) := Fin.ext h8
    rw [he]
    exact ok8
  by_cases h9 : d.val = 9
  · obtain he : d = (9 : Col) := Fin.ext h9
    rw [he]
    exact ok9
  by_cases h10 : d.val = 10
  · obtain he : d = (10 : Col) := Fin.ext h10
    rw [he]
    exact ok10
  by_cases h11 : d.val = 11
  · obtain he : d = (11 : Col) := Fin.ext h11
    rw [he]
    exact ok11
  by_cases h12 : d.val = 12
  · obtain he : d = (12 : Col) := Fin.ext h12
    rw [he]
    exact ok12
  by_cases h13 : d.val = 13
  · obtain he : d = (13 : Col) := Fin.ext h13
    rw [he]
    exact ok13
  by_cases h14 : d.val = 14
  · obtain he : d = (14 : Col) := Fin.ext h14
    rw [he]
    exact ok14
  by_cases h15 : d.val = 15
  · obtain he : d = (15 : Col) := Fin.ext h15
    rw [he]
    exact ok15
  by_cases h16 : d.val = 16
  · obtain he : d = (16 : Col) := Fin.ext h16
    rw [he]
    exact ok16
  by_cases h17 : d.val = 17
  · obtain he : d = (17 : Col) := Fin.ext h17
    rw [he]
    exact ok17
  by_cases h18 : d.val = 18
  · obtain he : d = (18 : Col) := Fin.ext h18
    rw [he]
    exact ok18
  by_cases h19 : d.val = 19
  · obtain he : d = (19 : Col) := Fin.ext h19
    rw [he]
    exact ok19
  by_cases h20 : d.val = 20
  · obtain he : d = (20 : Col) := Fin.ext h20
    rw [he]
    exact ok20
  by_cases h21 : d.val = 21
  · obtain he : d = (21 : Col) := Fin.ext h21
    rw [he]
    exact ok21
  by_cases h22 : d.val = 22
  · obtain he : d = (22 : Col) := Fin.ext h22
    rw [he]
    exact ok22
  by_cases h23 : d.val = 23
  · obtain he : d = (23 : Col) := Fin.ext h23
    rw [he]
    exact ok23
  by_cases h24 : d.val = 24
  · obtain he : d = (24 : Col) := Fin.ext h24
    rw [he]
    exact ok24
  by_cases h25 : d.val = 25
  · obtain he : d = (25 : Col) := Fin.ext h25
    rw [he]
    exact ok25
  by_cases h26 : d.val = 26
  · obtain he : d = (26 : Col) := Fin.ext h26
    rw [he]
    exact ok26
  have hd := d.isLt
  omega

end A186564.Local

/- For each rightmost column, enumerate all admissible words and verify that filtering selects exactly the listed strips. -/
namespace A186564.Local

set_option maxRecDepth 16000 in
private def reach0Certificate : PLift ((blockWords 0).filter focus = focusedWords 0) := by
  constructor
  decide +kernel

private theorem reach0 : (blockWords 0).filter focus = focusedWords 0 := reach0Certificate.down

set_option maxRecDepth 16000 in
private def reach1Certificate : PLift ((blockWords 1).filter focus = focusedWords 1) := by
  constructor
  decide +kernel

private theorem reach1 : (blockWords 1).filter focus = focusedWords 1 := reach1Certificate.down

set_option maxRecDepth 16000 in
private def reach2Certificate : PLift ((blockWords 2).filter focus = focusedWords 2) := by
  constructor
  decide +kernel

private theorem reach2 : (blockWords 2).filter focus = focusedWords 2 := reach2Certificate.down

set_option maxRecDepth 16000 in
private def reach3Certificate : PLift ((blockWords 3).filter focus = focusedWords 3) := by
  constructor
  decide +kernel

private theorem reach3 : (blockWords 3).filter focus = focusedWords 3 := reach3Certificate.down

set_option maxRecDepth 16000 in
private def reach4Certificate : PLift ((blockWords 4).filter focus = focusedWords 4) := by
  constructor
  decide +kernel

private theorem reach4 : (blockWords 4).filter focus = focusedWords 4 := reach4Certificate.down

set_option maxRecDepth 16000 in
private def reach5Certificate : PLift ((blockWords 5).filter focus = focusedWords 5) := by
  constructor
  decide +kernel

private theorem reach5 : (blockWords 5).filter focus = focusedWords 5 := reach5Certificate.down

set_option maxRecDepth 16000 in
private def reach6Certificate : PLift ((blockWords 6).filter focus = focusedWords 6) := by
  constructor
  decide +kernel

private theorem reach6 : (blockWords 6).filter focus = focusedWords 6 := reach6Certificate.down

set_option maxRecDepth 16000 in
private def reach7Certificate : PLift ((blockWords 7).filter focus = focusedWords 7) := by
  constructor
  decide +kernel

private theorem reach7 : (blockWords 7).filter focus = focusedWords 7 := reach7Certificate.down

set_option maxRecDepth 16000 in
private def reach8Certificate : PLift ((blockWords 8).filter focus = focusedWords 8) := by
  constructor
  decide +kernel

private theorem reach8 : (blockWords 8).filter focus = focusedWords 8 := reach8Certificate.down

set_option maxRecDepth 16000 in
private def reach9Certificate : PLift ((blockWords 9).filter focus = focusedWords 9) := by
  constructor
  decide +kernel

private theorem reach9 : (blockWords 9).filter focus = focusedWords 9 := reach9Certificate.down

set_option maxRecDepth 16000 in
private def reach10Certificate : PLift ((blockWords 10).filter focus = focusedWords 10) := by
  constructor
  decide +kernel

private theorem reach10 : (blockWords 10).filter focus = focusedWords 10 := reach10Certificate.down

set_option maxRecDepth 16000 in
private def reach11Certificate : PLift ((blockWords 11).filter focus = focusedWords 11) := by
  constructor
  decide +kernel

private theorem reach11 : (blockWords 11).filter focus = focusedWords 11 := reach11Certificate.down

set_option maxRecDepth 16000 in
private def reach12Certificate : PLift ((blockWords 12).filter focus = focusedWords 12) := by
  constructor
  decide +kernel

private theorem reach12 : (blockWords 12).filter focus = focusedWords 12 := reach12Certificate.down

set_option maxRecDepth 16000 in
private def reach13Certificate : PLift ((blockWords 13).filter focus = focusedWords 13) := by
  constructor
  decide +kernel

private theorem reach13 : (blockWords 13).filter focus = focusedWords 13 := reach13Certificate.down

set_option maxRecDepth 16000 in
private def reach14Certificate : PLift ((blockWords 14).filter focus = focusedWords 14) := by
  constructor
  decide +kernel

private theorem reach14 : (blockWords 14).filter focus = focusedWords 14 := reach14Certificate.down

set_option maxRecDepth 16000 in
private def reach15Certificate : PLift ((blockWords 15).filter focus = focusedWords 15) := by
  constructor
  decide +kernel

private theorem reach15 : (blockWords 15).filter focus = focusedWords 15 := reach15Certificate.down

set_option maxRecDepth 16000 in
private def reach16Certificate : PLift ((blockWords 16).filter focus = focusedWords 16) := by
  constructor
  decide +kernel

private theorem reach16 : (blockWords 16).filter focus = focusedWords 16 := reach16Certificate.down

set_option maxRecDepth 16000 in
private def reach17Certificate : PLift ((blockWords 17).filter focus = focusedWords 17) := by
  constructor
  decide +kernel

private theorem reach17 : (blockWords 17).filter focus = focusedWords 17 := reach17Certificate.down

set_option maxRecDepth 16000 in
private def reach18Certificate : PLift ((blockWords 18).filter focus = focusedWords 18) := by
  constructor
  decide +kernel

private theorem reach18 : (blockWords 18).filter focus = focusedWords 18 := reach18Certificate.down

set_option maxRecDepth 16000 in
private def reach19Certificate : PLift ((blockWords 19).filter focus = focusedWords 19) := by
  constructor
  decide +kernel

private theorem reach19 : (blockWords 19).filter focus = focusedWords 19 := reach19Certificate.down

set_option maxRecDepth 16000 in
private def reach20Certificate : PLift ((blockWords 20).filter focus = focusedWords 20) := by
  constructor
  decide +kernel

private theorem reach20 : (blockWords 20).filter focus = focusedWords 20 := reach20Certificate.down

set_option maxRecDepth 16000 in
private def reach21Certificate : PLift ((blockWords 21).filter focus = focusedWords 21) := by
  constructor
  decide +kernel

private theorem reach21 : (blockWords 21).filter focus = focusedWords 21 := reach21Certificate.down

set_option maxRecDepth 16000 in
private def reach22Certificate : PLift ((blockWords 22).filter focus = focusedWords 22) := by
  constructor
  decide +kernel

private theorem reach22 : (blockWords 22).filter focus = focusedWords 22 := reach22Certificate.down

set_option maxRecDepth 16000 in
private def reach23Certificate : PLift ((blockWords 23).filter focus = focusedWords 23) := by
  constructor
  decide +kernel

private theorem reach23 : (blockWords 23).filter focus = focusedWords 23 := reach23Certificate.down

set_option maxRecDepth 16000 in
private def reach24Certificate : PLift ((blockWords 24).filter focus = focusedWords 24) := by
  constructor
  decide +kernel

private theorem reach24 : (blockWords 24).filter focus = focusedWords 24 := reach24Certificate.down

set_option maxRecDepth 16000 in
private def reach25Certificate : PLift ((blockWords 25).filter focus = focusedWords 25) := by
  constructor
  decide +kernel

private theorem reach25 : (blockWords 25).filter focus = focusedWords 25 := reach25Certificate.down

set_option maxRecDepth 16000 in
private def reach26Certificate : PLift ((blockWords 26).filter focus = focusedWords 26) := by
  constructor
  decide +kernel

private theorem reach26 : (blockWords 26).filter focus = focusedWords 26 := reach26Certificate.down

theorem focusComplete (d : Col) : (blockWords d).filter focus = focusedWords d := by
  by_cases h0 : d.val = 0
  · obtain he : d = (0 : Col) := Fin.ext h0
    rw [he]
    exact reach0
  by_cases h1 : d.val = 1
  · obtain he : d = (1 : Col) := Fin.ext h1
    rw [he]
    exact reach1
  by_cases h2 : d.val = 2
  · obtain he : d = (2 : Col) := Fin.ext h2
    rw [he]
    exact reach2
  by_cases h3 : d.val = 3
  · obtain he : d = (3 : Col) := Fin.ext h3
    rw [he]
    exact reach3
  by_cases h4 : d.val = 4
  · obtain he : d = (4 : Col) := Fin.ext h4
    rw [he]
    exact reach4
  by_cases h5 : d.val = 5
  · obtain he : d = (5 : Col) := Fin.ext h5
    rw [he]
    exact reach5
  by_cases h6 : d.val = 6
  · obtain he : d = (6 : Col) := Fin.ext h6
    rw [he]
    exact reach6
  by_cases h7 : d.val = 7
  · obtain he : d = (7 : Col) := Fin.ext h7
    rw [he]
    exact reach7
  by_cases h8 : d.val = 8
  · obtain he : d = (8 : Col) := Fin.ext h8
    rw [he]
    exact reach8
  by_cases h9 : d.val = 9
  · obtain he : d = (9 : Col) := Fin.ext h9
    rw [he]
    exact reach9
  by_cases h10 : d.val = 10
  · obtain he : d = (10 : Col) := Fin.ext h10
    rw [he]
    exact reach10
  by_cases h11 : d.val = 11
  · obtain he : d = (11 : Col) := Fin.ext h11
    rw [he]
    exact reach11
  by_cases h12 : d.val = 12
  · obtain he : d = (12 : Col) := Fin.ext h12
    rw [he]
    exact reach12
  by_cases h13 : d.val = 13
  · obtain he : d = (13 : Col) := Fin.ext h13
    rw [he]
    exact reach13
  by_cases h14 : d.val = 14
  · obtain he : d = (14 : Col) := Fin.ext h14
    rw [he]
    exact reach14
  by_cases h15 : d.val = 15
  · obtain he : d = (15 : Col) := Fin.ext h15
    rw [he]
    exact reach15
  by_cases h16 : d.val = 16
  · obtain he : d = (16 : Col) := Fin.ext h16
    rw [he]
    exact reach16
  by_cases h17 : d.val = 17
  · obtain he : d = (17 : Col) := Fin.ext h17
    rw [he]
    exact reach17
  by_cases h18 : d.val = 18
  · obtain he : d = (18 : Col) := Fin.ext h18
    rw [he]
    exact reach18
  by_cases h19 : d.val = 19
  · obtain he : d = (19 : Col) := Fin.ext h19
    rw [he]
    exact reach19
  by_cases h20 : d.val = 20
  · obtain he : d = (20 : Col) := Fin.ext h20
    rw [he]
    exact reach20
  by_cases h21 : d.val = 21
  · obtain he : d = (21 : Col) := Fin.ext h21
    rw [he]
    exact reach21
  by_cases h22 : d.val = 22
  · obtain he : d = (22 : Col) := Fin.ext h22
    rw [he]
    exact reach22
  by_cases h23 : d.val = 23
  · obtain he : d = (23 : Col) := Fin.ext h23
    rw [he]
    exact reach23
  by_cases h24 : d.val = 24
  · obtain he : d = (24 : Col) := Fin.ext h24
    rw [he]
    exact reach24
  by_cases h25 : d.val = 25
  · obtain he : d = (25 : Col) := Fin.ext h25
    rw [he]
    exact reach25
  by_cases h26 : d.val = 26
  · obtain he : d = (26 : Col) := Fin.ext h26
    rw [he]
    exact reach26
  have hd := d.isLt
  omega

end A186564.Local

/- All remaining strips have class zero and no successor. The certified classes therefore give an exact quotient for all completion counts. -/
namespace A186564.Local

open A186564Certificate OMA.S_oeis_a186564

structure Reports : Prop where
  checked : ∀ d : Col, (focusData d).all consistent = true
  covered : ∀ d : Col, (blockWords d).filter focus = focusedWords d

theorem focusFacts (reports : Reports) (d : Col) (p : Word × ClassId) (hp : p ∈ focusData d) :
    classOf p.1 = p.2 ∧ jointEdges p.1 = true := by
  have h := List.all_eq_true.mp (reports.checked d) p hp
  simpa [consistent] using h

theorem outside {w : Word} (h : focus w = false) : viable w = false ∧ classOf w = 0 := by
  simpa [focus] using h

theorem goodMember (w : Word) (ok : valid columnTest w = true) :
    w ∈ grow columnChoices w.length := by
  induction w with
  | nil => simp [grow]
  | cons a t ih =>
    obtain ⟨ht,ha⟩ := Bool.and_eq_true_iff.mp ok
    apply List.mem_flatMap.mpr
    refine ⟨t,ih ht,List.mem_map.mpr ⟨a,?_,rfl⟩⟩
    match t with
    | b::c::d::u => simpa [columnChoices,columnTest,isTile] using ha
    | [] => simp [columnChoices]
    | [_] => simp [columnChoices]
    | [_,_] => simp [columnChoices]

theorem all_edges (reports : Reports) (s : Strip) (hs : valid columnTest (stripWord s) = true) :
    jointEdges (stripWord s) = true := by
  cases h : focus (stripWord s) with
  | false =>
    obtain ⟨hv,hc⟩ := outside h
    simp only [jointEdges,hv,Bool.false_eq_true,if_false,hc]
    rfl
  | true =>
    have mem := goodMember (stripWord s) hs
    have l : (stripWord s).length = 7 := List.length_ofFn
    rw [l,words_decompose] at mem
    obtain ⟨d,_,hb⟩ := List.mem_flatMap.mp mem
    have hf : stripWord s ∈ (blockWords d).filter focus := List.mem_filter.mpr ⟨hb,h⟩
    rw [reports.covered] at hf
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hf
    exact he ▸ (focusFacts reports d p hp).2

def delta (i : ClassId) (w : Word) : Int := indicator i (classOf w) - indicator i 0

theorem splitMass (l : List Word) (i : ClassId) :
    (l.map (fun w => indicator i (classOf w))).sum =
      (l.length : Int) * indicator i 0 + ((l.filter focus).map (delta i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : focus a with
    | false =>
      have hc := (outside h).2
      simp [h,ih,hc,add_mul]
      ring
    | true =>
      simp [h,ih,add_mul,delta]
      ring

theorem focusMass (reports : Reports) (d : Col) (i : ClassId) :
    (((blockWords d).filter focus).map (delta i)).sum =
      ((focusData d).map (fun p => indicator i p.2 - indicator i 0)).sum := by
  rw [reports.covered,focusedWords,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp [delta,(focusFacts reports d p hp).1]

theorem filterBlocks {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).filter p = xs.flatMap (fun x => (f x).filter p) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem massNumbers (i : ClassId) :
    (12122 : Int)*indicator i 0 +
        ((List.finRange 27).map (fun d => ((focusData d).map (fun p => indicator i p.2 - indicator i 0)).sum)).sum =
      totalsMap classSize (indicator i) := by
  have h : ∀ j : ClassId, (12122 : Int)*indicator j 0 +
        ((List.finRange 27).map (fun d => ((focusData d).map (fun p => indicator j p.2 - indicator j 0)).sum)).sum =
        totalsMap classSize (indicator j) := by decide +kernel
  exact h i

theorem class_sizes (reports : Reports) (i : ClassId) :
    totalsMap (fun _ : Strip => 1) (liftClasses assignment (indicator i)) =
      totalsMap classSize (indicator i) := by
  let f (t : Word) := indicator i (classOf t)
  let g (s : Strip) := (assignment s).elim 0 (indicator i)
  have h : totalsMap (fun _ : Strip => 1) (liftClasses assignment (indicator i)) = ∑ s : Strip, g s := by
    simp [totalsMap,liftClasses,g]
  rw [h,← colEquiv.symm.sum_comp g]
  calc
    _ = ∑ w : Fin 7 → Col, if valid columnTest (List.ofFn w) then f (List.ofFn w) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      change (assignment (fromCols w)).elim 0 (indicator i) = _
      have hw : colsOf (fromCols w) = w := colEquiv.right_inv w
      simp only [assignment,stripWord,hw]
      split <;> rfl
    _ = ((grow columnChoices 7).map f).sum := (growSum _ _ columnEach 7 f).symm
    _ = _ := by
      change ((grow columnChoices 7).map (fun w => indicator i (classOf w))).sum = _
      rw [splitMass,wordCount,words_decompose,filterBlocks,flatSum]
      simp only [focusMass reports]
      exact massNumbers i

theorem finiteClaims (reports : Reports) : UniformCheck ∧ InitialCheck :=
  from_local_counts assignment start_model (class_sizes reports) (class_edges (all_edges reports))

end A186564.Local

namespace A186564.Local

theorem countingChecks : A186564Certificate.UniformCheck ∧ A186564Certificate.InitialCheck :=
  finiteClaims ⟨focusConsistent,focusComplete⟩

theorem fixed_strip_recurrence : A186564Certificate.UniformCheck := countingChecks.1

theorem first_thirteen_counts : A186564Certificate.InitialCheck := countingChecks.2

end A186564.Local

theorem OMA.solution : type_of% @OMA.S_oeis_a186564.main :=
  A186564Certificate.from_finite_checks A186564.Local.fixed_strip_recurrence A186564.Local.first_thirteen_counts
