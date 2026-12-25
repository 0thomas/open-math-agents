import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 48453 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 208 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2

variable {e : Nat}

/-- Colourings (true = red) whose cells in `[e, 278 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 279 ∧ ∀ x, e ≤ x → x < 279 - e → c x = c (278 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def forceBlue17 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma forceBlue17_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (forceBlue17 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def twoBlue17At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma twoBlue17At_sub {M u b d i} (h : Bit (twoBlue17At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => twoBlue17At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc twoBlue17At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 512 ∧ k ≤ 256 ∧ ∀ y, y < 512 → p.testBit y = true →
    y + k < 560 ∧ y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 512)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 512 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 512 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2.2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := (hq _ (hsmall _ hpx) hpx).1
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).2.1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
lemma pat256_ok : SwpOk pat256 256 := by decide +kernel
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 512 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
  (swp (tiles g pat2) 2
  (swp (tiles g pat4) 4
  (swp (tiles g pat8) 8
  (swp (tiles g pat16) 16
  (swp (tiles g pat32) 32
  (swp (tiles g pat64) 64
  (swp (tiles g pat128) 128
  (swp (tiles g pat256) 256
  m)))))))))
lemma xor_all : ∀ x, x < 512 → (((((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128) ^^^ 256) = 511 - x := by
  decide +kernel
lemma xor512 {x k : Nat} (hx : x < 512) (hk : k < 512) : x ^^^ k < 512 :=
  Nat.xor_lt_two_pow (n := 9) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 512) (h : AtBit j (rev g m) x) :
    AtBit j m (511 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor512 hx (by decide : 1 < 512)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor512 b0 (by decide : 2 < 512)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor512 b1 (by decide : 4 < 512)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor512 b2 (by decide : 8 < 512)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor512 b3 (by decide : 16 < 512)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor512 b4 (by decide : 32 < 512)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor512 b5 (by decide : 64 < 512)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor512 b6 (by decide : 128 < 512)
  have h8 := swp_at pat256_ok hj b7 h7
  have b8 := xor512 b7 (by decide : 256 < 512)
  rwa [xor_all x hx] at h8
/-- The cells in `[e, 278 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (279 - 2 * e)) e) (low 279)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 279 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 233) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 233) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 511 - (x + 233) = 278 - x by omega] at h1
    have hc := hf (278 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 r0
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
-- Split cells in order of decreasing frequency. A short index
-- names the most common cells. The last 8 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x21cff7cc52120973c49e3047f0540cf70986c42ed080103aef7a865c70c70bcc66d30f44014e9118002e1f043ac5e270709615066fb5cacea1cb642452800b4561447b55ba62688d5ca5c14bd9b41666bb204db731a08e260c3d210f87733862c66e0dc34321ea09f48725105acf2062f93c9a1432d8a49700b89077163c16e1c7110c40b460bf1bcbd63ac86cc3228f97ed2500fc549b2d17948ba5c138aa3b740d0f85d2332844b11230954cf210e8ae53381f9a8593a10070a54fb24fabb27944c8736819966af5199c96505aaaca8ae32aa4e25f34a1502e4642e4d6d842300dabc56b30b6442c0f138b05b274c079181309a633da654291621bcc2973aa9cfe93

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 120 i then Nat.add i (Nat.mul 8 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 120 (indexOf a) then 12 else 8)

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
/-- An avoiding colouring whose pairs inside the pair `(139 - q, 139 + q)` are equal. -/
lemma not_goal {c : Nat → Bool} {q : Nat}
    (hs : ∀ i : Nat, i < q → c (139 - i) = c (139 + i))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal (140 - q) 279 c := by
  rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
  · refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
    cases b <;> simp at ht <;> omega
  · apply hns
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    by_cases hx : x ≤ 139
    · have h := hs (139 - x) (by omega)
      rwa [show 139 - (139 - x) = x by omega, show 139 + (139 - x) = 278 - x by omega] at h
    · have h := hs (x - 139) (by omega)
      rw [show 139 - (x - 139) = 278 - x by omega, show 139 + (x - 139) = x by omega] at h
      exact h.symm

def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal e 279 c) (hc : ClosedState e 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- After each propagation pass, repack the lanes that have not closed yet.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail e tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal e 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (e g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e g h code s = true) : ClosedState e 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
private theorem part0 : ClosedState (140 - 5) 279 (0x400000000000050004100004000000004000000000000000000, 0x400000401000000040000000000000000000000000000) :=
  (br 174
(k 8 14 0x14d76129fd144ddf3581845df3581c74030080601cd0078cbc6d56ba4b64fb2dc9f632735060c1b67cb7921e2096d5a16c7e4fc744d1785e0e0fe5fa6fd4d3c8b6089343c740741f34bc0c8d740ce143c19cf89a332d2301e6f33b04a9b5130514d90782cc80782888577c7705e4792d900a224ce0878d9be9a0e1fa86612ec8e84a26c97243c5c6081781e087e9140f058311a79080a22b2c6d5f2f909b41458282aa287ba7d8dee178e097cec83c108be2f8183e085e791500c0b644145c9724171128a228142c1c0403d520a2e1b8be479c905f64543703808d80b24b680b6d1f178ba5a9e8ca0b1fad4f87)
(br 180
(br 96
(k 4 6 0x1080e3ad9cfcec0a81546312173)
(br 126
(k 8 13 0x1344de338c044fe18047ec20c63ff0f858fd8654a3076a2332d084090cdec9a863289a9f602b60042f9a7da28120a16c35a02607008020ae23ba914d94008988ace3093dc142e14750581084829821fdb10de6a10b6fda9066a6016a400afba849a17d2c20d7529a1ee4c4da91aebf4059f765310ca1b33fc16a41d8c876335889fa0b52c23d8840393dd1534c4ffc1dd4802f4d4b08c47c04d34644d510043f91dce41594b463815ec04829087f014d5b7f1)
(k 7 12 0x1f17ccd6f0fdcc7f139a7e80a3a89884050084cdc1833c30f87a015b0dc9f61cc7e4b6005d2360096d4c9f6662619866791c41603865b099f0fc0200802ea26211b2133f02c04260cfd45b134be40b8f89ab6fe23689ab62697c89a0040e9a5f2ba660fe26753012685f23d935fc5d46d1356c5f266122193c0e02eb6fe25f601c856da3014da072f99f210f)))
(br 184
(br 126
(k 7 11 0xa20244c090ffa124a04e39b86b255d04fd233f10a3d7ba1fa93f5047aaa08c5d491ab18a3d6cf4622ea40d859f98432986a4a21ea458e163e06ea412bbea4bcc27fe288842464c9594b5fc4048121ee471307d3f93fe8484cce6e11c4c86047911b13255dc9)
(k 8 13 0x6b2a4fa260244c095507e126e012c61fa018662a04df592768aba1ee026a404beaa46c2e84c5d99630fd0fe2fa1fb8fa5e61ee8b360f50823d1f04c17764265bba1b8425322955f427be82b52ba8213d54267b067ea1094c3f331d6763587eba662fc5c843f098307a878139301626fee75df8260fcccdd3f5eb2d1340b131f1d03f7f71758c42ee668fccc0f009833f01377049ff48fc8773f2f93b1344d5d1acc2261740d4ccd2173174120fc7df4133db8d921f87f58e8be1366804c2b363ee062f1e32f23))
(br 170
(br 116
(k 7 12 0x2783d44f8516a06177300317e999683fc054cc140b031e45dcc0b8500bd90ce15046c80504d9758fceef483c0540218898180213177301606170160617cf385c96d24410e4b68c9ed9f00392470dadfa070f00e1e923e0c99e1719eda3b07332dad)
(br 196
(k 7 11 0xcd6c7524c92bf1f9996e7c71979187900a9efaa92106c00c742c041d3f13c0c8180f191d18da07526ea092a42e6d211f1347b268481765268982e42b6fe236805115b00abe4517ed9602af915d43f0c8e898511f20c5c4fd6a780a3042e7db48421ad875a9830833eda2d8c8480081f18039a00c0401cd2f23c9)
(k 7 13 0x1f8096c420900e3e33ad86a7e9fa3b4d9af10824e409364de0a2f80272a63f27c1feda9fa46398e6661f0ec00de4be2e3b1ac0216d4ae998765482fd8292bc9145c8419d48bc43213060260c1f5f83ebf837d0ff2474cd3b8841fd488ad9633b00d920083d60c1f7334090b1de4f19781f0120603923a004015d1b44c0cc121732341)))
(br 160
(k 6 10 0x8aa1870da215b67c4d1f410fa8f36b351fe45eb61e468058d7d03fac876d05c9e8d1f0da12210426e5d3f50a14fbad3f88f611668f68608bf882c6ad808b0c117f1058d3539)
(br 196
(k 8 13 0x170081c7e2d9044f4118df0490a08281ee41bf37411269a80682f2395d09a7600f047600c469e3b16c82da3f600d3f7c84030fd8067603f40e644c00a088c11019ec3d08870be63ccd411a989a1fa00cfdd5e7f18f31344d5d8b410467eeaf439eb5836d19183a0e9fc88f240de75ee9fa5e65f51ae3cc05b680a035b3f91f4061ee6a3fea7e4231347df4438f88ea46f89e27ef9ac0c2f82096d411e41199e7b6f5037f0a91fabc9ff5bccdea0841407bf820fdd5e0a17ec87afdf03113d5f)
(k 7 10 0x648ea08d64171918a1c91541ba10f707c5087b96d68008dd09acc917ca2e1c38210cad8b6ad5f50be6f5b3f50246333008a9369980774456184f5fc935870249fa873796c0127e87b83fb2d6d2339029a7dcf8beea213f50040613e846e422081ee7eabe4607e8cb552fa28051b17dd62018046e8c5f38602e03455fc9873d)))))))

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState (140 - 5) 279 (0x400000000000050004100004000000400000000000000000000, 0x400000401000000040000000014000000000000000000) :=
  (br 56
(br 160
(k 8 13 0x1304a74e13f5082ae26bac347c048869bc31a2688a1e235ad3f45ff017632db3a28ced6373f502e68b5898128b82848120687cb6ce7ea0b8240326868786b1d824dc0b2a43e760b1a4e3589c2e81fa9fa268206ed57e610f02ee71b6e920688617a900963191c2d62185d14c7521d836e606826a4ff0c128b934193582a2e06b605e341a13406b6ae0685ea47c3d4034e8018b8fb9a8018fb9adf8e68d5b2f)
(br 180
(br 60
(k 7 12 0x49aa7b86b432ff027456fb3a482184a69cc633b3f95b812068ecfe155517c2109050ae3e014bdcbb52048093abfa014249d5fb630137d3f72faa28760482866273336820253226098340ba28aae8860d0aaa8e60907ec6761fbac030d012c60d3f9b7673f5)
(k 8 13 0x11f218e193c6d44f10cad9fc84f10d2db784831a7ada87cec3b02476df1a47d8bc4d6025ac2e2f1c31ad3c4268080d6c3e2fe80b0d9b04c6a05988d62f11f7b5410fa53014fdcfe429898e60b676f17f506378cc505ea4ea2a5ec570a826763199809b1398eea4ff0c0d2ba246b0a837120ad88134510c14eea47c270080c4d0f02e097d35c6ad87a805d3dc0c4c7a1dbbc0b826760b560fe1a123d8bad82e0289f2ce137e7f201e060a3b8796b134fd09f2273682105742604c5c22dab7b39fa8ba7f1ed7e1d8fe44edf0b6707f24e5d058d49))
(br 184
(k 8 13 0x2d2a8fd43982c359c0a95c1a0aae8b82e81968fd419d907c7e1e12362482e9299d24351e97df87e1a8f4bc2e92a4da8c60380d14435501c0782049299c5d2a8061de08c64b368209554ce7ea5a6601c0c3200c3432120c83f417b87e8d95255be87e1e414507c25414f5152eb255517e4a39bac2abf0681ae8b8920f0a6069fa1e8415d3f3f56b1310c431144e5d172505c4c3b0767ee60b678d)
(br 170
(k 8 12 0x2edf02b3a123382d7cd900b58beadd4504d0ba2848ce32514543bd95faf114931de083b27e825f4ffece1ee0ffd2435b51d61909094e6ab175b6f2a43e5b2fc5f90ad978210500a4e2602a74014050fb5d45353f90768a1ee921e0685ca93b04d24268681385490ae3ee5f6a3583ee5f7e3581373171f274090c81236054bde74211acfee013305c301a33052fdb18ae73108014cea5bcc92766b0cc5e20a8c84a283b86999cc0a8dab8f20919992d41)
(k 7 13 0x2e1f8848280b7e1545c02d580c256c04bf8437f5d14c05849b9ad9c3b076ff20ed15a2921207692127f602c24093baf05017735b6f0dc6b0d816a6ce0b6bc14e6340485f517555b1c9fa81dd482c141ee14d741d8bed44f907ceebc14d409848ae1ea154935d57086a45c93195b0f)))))
(br 126
(br 184
(k 6 10 0xd601d25d607a8ca5a1a02a5a860707b6539969fb1b38059bbd82e2a11c70130a471784e47308f8b40945012a604be8d89810cdcba42120d762535514c266b5d1725)
(br 180
(br 200
(k 5 7 0x2286509370424d6306ae83fa6804015084a99b26b4513)
(br 228
(k 6 8 0x9809c7371147bc72fcb6de17fc9ee3ecea29fd8163d8081cfe59c27c848766ba7b809279d4513adb093705)
(k 8 13 0x764989a771fe1886282004c4ffc2fea08f8120b87c058280ab67f2678bc4ffd3df34850c50a7fe208faf88c73d98805a905c2e1f1801c046426b58e3afd1347f426a4c55a025fdd9e024658c0420bd21352c233dc6e633d5276c27fe1ff8133fd3fb04c4d3b04c1082f6b1c3ed3f402cea08f8210509a128f6f1bc10829fcf18434d6fb5b0f50ee0a005094f93fd00131b3849aa7b8aa4d136b44d7f51ad0cbfc4d0caaa2e3b04fa237df0640298d15945fa109343f3b8fd0028a0fb1fa9fb8050070e776c24fe4551b612770503b7fd553f5412d)))
(br 160
(k 5 9 0x3534226e044ec15247c6680a6f00905cd93657b08ad8055b2380a5b2f39)
(k 8 16 0x7b09012c7e83dc7fa7e212ba0ec259c22ae9b26ca7c8865fe0bbd686ff2aa8e18c143d845959ce4319281ace1b80e016739dd17479048282626bf8c60d09895751d24b465156241d84935441d8e43d44528a3f685ff1fd82974133f81228bcaea383b0951d743b050f491f04b3e6171ec2547e33a447e33bd7c64c0b92b787f126ca12f71e0e45dcc7f048171504a1837ded243c145083c2419424dc1755012a6ba8e4a42b6109340e43086126e0d94cba260248486070085309370167f6d6ce084777b091ec04091b80b09134f905c289082c24540a85c2d7f705ea4247f7113b0535))))
(br 46
(br 196
(k 7 11 0x2698f097675069e936bb134b7412f09a662686988fb83f750c4cc1ea689ac21b3ea15ae1639fb084d0d5481a26d8ab4ccc70c17881c5d2fb90c2f109a9570767eea2a4341b5761144002d6cf4d0da9311f00c9b4d06413e15705c03269987eae268684de14f76fb00d5d0371dc20638435343ec088199a3db34fe464a13d8f60489818ea3f94d0dbb5b)
(br 216
(br 48
(k 6 10 0xc70aaec213a836640d630da0713304157f13d44f8413c75dafe81713639280d9931b8c8f0422e0d3f70fb00374b6835344d04898036d8f151b4454c96932c331bb9b)
(br 60
(k 8 12 0x990fe70c5f2c4132fb034c70ddca122806afdb5915dcfc40913376ee2e9284bb214d8c174ff47ee1ee3f54513b70c64d3b0a863e9619fc8f6474c801239fbf49622fb02a8a9d31c377e10d6098f268ba0905df5fdc048d94c6bb04cc14304cc157d5b4312b83ed76020357407ca98144c511ec142402898159d028482e42bf6c60fa2e091319adfa05466c4268a815740d87f5bf44ccca9678fcf61b424555c6d214502e5e791b5cac137e898321231864a16d5703fa1dc7e455b4846300ba82a1570c0479130d999b)
(k 7 10 0x6a3c5ba7a86e3184c7f78229be4ffc571f707bcdadcbc708980404cdc78cf3acdb7c833130549ea42bfa00c4c03269999e4db853d48514c40347dc198fbdb81221e12dd767a048061aa907f4afd9f1333f31c3)))
(br 164
(k 6 9 0x5bb683402ce00802667506cc8fa0f71b35fba2eb74e56c29be89a0d5d490df372f81ad6bf63696c2f8c81c4c5f0d993d)
(br 160
(k 5 7 0x4d00c4c3f900ddc278415213c3867e4784c120d1f1345d035b)
(k 8 13 0x23ae809551141eeba3902a093cae83f95d8b492d07dc158b1c89ea6b1e57516923e07d80d21018a85d018a9c8120351e2aaadeb62f8427fd090984ce09091e010902eda070ed3f24f99901d144d54071144f522bbbf8269fe0982dafeafd87da7c84f99902a9fe8a8e0124dc13f8f803155bed5d183326b042feaafd3b82b1fa120fea5745094ff062616d1b2660ccc4611b13054260540c249cb427c8540d6cfe44f71ad44369d8062a8a1d8763e9ea8e08eaa09bc9d612da72adb7b3f08095d1f4ba260982519c9ccc26ba1bec8135d3fdd0eece04957640380f0c6d07e8f2364f56700c6d3ea7ba289f08aa133db7)))))
(k 7 11 0x15761fcab0c2689e626ea2ec247ec757109c20393a48070fd6398fde4789fa38f85d074d904208bdc1c07548faff84038037fc24d9f8135704c8f571087d91e0b899d8fa4c287e09b1cbf3bf3c9c5f90dd97c83e2708421bfbbaf084274dee8172702f564d9b4f903f95d9b05f843ed241fb1c1fa9f2638fce1450fb475b))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState (140 - 5) 279 (0x400000000000050004100004000000000000000000000000000, 0x400000401000000040000000404000000000000000000) :=
  (br 90
(br 76
(br 132
(k 7 10 0xebace22898ba5a1c5740b8d0aa120aaeafa8498f12557d43d1c9c4f74e826d60a2171a132748b6b7f7eb06b8d370cd74451304c7ec51236545f28ec76e2e877329c57426ea00206715d519b)
(br 12
(k 8 13 0x38c49ec5f4d075acab8b808b89357c43e8d011b08c5704f284d0937c8be5441755c942a2e09a7f709a123746bea05edf9cb404d5c5cbc5d0b6fea1f0b43e5f6bea0be5242f9ed0f470441b510bc4c547ff68265a3557870305181c3a48b22fb71b85a17191180611b3d4cc9a268689ac62eb444602a20e0f836018477c446c481dbe43e31a33a462558058a3ebe20dac42d193a4211f37c8c5465428f38a2470f2f993)
(k 8 12 0x2482f949bb5b85d8b5b8bc2dae84d1c176582117bff84ae235a6ae87d378289a4f39161350c0e6a1a979ce1f07d6d1c1f6c41f1b3701c26255d0a2228b01cd415263408d355fda3504c4a145ac44057d27c8def4287eeaf904409db819798fd18ce059d09a1a17847be0e5f29200dd63e265d7ceb6478a4a387810e240c422b857171b1ad58f8ae06c3f26a3923818011118b621b57712d87)))
(br 64
(br 126
(k 6 9 0xb12987f52e21c7947eca024d6924fa393e5e164e14ea4e565152e20e329f84507d8423fa1217c20b867168358fed18fdb29f8ce04a281362530bb7)
(k 8 13 0x4c81fade631d184fa31fb146da5e09d3e4010fb04efe011fd4722405d84e2423d86e7a8da2285f35bec9b2c8433a0da09b081a7d18fea480d1093dc7b005bf5623fbcea30423faa3bffd1394062f858e14d818b8be6b125ba952714c0b7480d1b68fc243f05c120480fca0f7518121fcd97cf9c7f40b838fc3ed24b1288514f91fd00e5f203a887da397d80482f36c75be68fd242aa8c259a2f01c17c3668127e03b356e9ee04812018be1b34093f0fb02442336cc660b0156e9e063fa921e26d242c9add43589884062e0587e660109c3136022dc7e44c3f62fcd4183))
(br 88
(br 102
(k 5 9 0x4d84d9b5f113460a09644ebe6751ca8ce024fccc410812063fabb5b2f9)
(k 8 12 0x1c3a34d417eac40d6e4632806465a43a3401a48870335a308c05351633f3f7062db5004011f9838031a01e1c018d51001491bcf8066a9f2a339de66769880124cf8d426a8994b46e878d4c6340113ccdf277f6cf9d66a1ae2a6a630e0cc04cf031341f207807479e624603c5a4600cc61c5f00133958708401679891dd8070180662476e7abe20d43fc3280f7b1d6e1386087baca0952272c9a8b27b0e00f9c01f3968f41edb8208fb83ac8b69fa0d8166c208d4c10f7590bc6dd363f29e20294c9ebdf0614c04424d00d81c9862018299a7889a06dbec5915030ffcf003010bb123cd))
(br 58
(k 8 12 0xb14d1621216198fd802211d407ed3ef84242c622a81f628c9b8806b3b8db821c9b8f096c68370fa091a4f390b41c444be389a8f8794205af83605afae18221e1b43dd865a05b09edd83b96ee83c0f8d81b189842c0f905af9d181f213c7c2c311699cee1cd866048586606859a9166f01409854368cd4c4031a86d1701944842106c0ecc046862403ab00a73da038340a82ce9a858f80d6d3b86608bb8181f615c06edc4b49e1c02d84fc33468efdecd012167e920829f33002bf6550b51cd89d02a0a4fbcd0149f60f1f74903ee0aa335278783)
(k 7 12 0x618018dab82f34e5519d27e20171b1300ccf0e6c5700667b2015908a05131293968060b00c665a0080cee0680c7d7c40dab82f3584370940601591866b36146266a4e6236807c83edb7a4be42c91f9c5f227881fe5f21fb319f0135705e68030f92f8b35849b31870f)))))
(br 170
(br 58
(br 76
(k 7 12 0x353417828322886f181e00ebea924e0078f9d3a3ee6a5d8128e11d279c0ef355a0e1758c0232718687cf813004d4655ae92bc0d490760f0e1344c4d070681bbbce4e5a02ca2ad073b449a88fb889439d42c4d51e30d1f026767187c23f39383e9d0f753f)
(br 116
(k 7 11 0x2d03c038f3eb650407079a80b27c3ef1e829f6731788f5d91c64730342c7d8403b180e0207db68a23e10c0efaeb23dceda2a3690603979a86d4137cd4ffc23fb404c73e38acca23f9e3986786ad15ca20e1dcd53c63008c851036d91054e6710db5)
(k 8 15 0x248f93e77e68bebc60f9c6613537a4da82acc9ac1226809269687cac53eccc134dfb22752d73054454fb11422ae9221f6be29996990258c153ee3c151153ec318053348f3b6c7969784f0131e3f60151f3ce13e7dc6c65f6b06820120487ff68d62f84a0cf849b68bec7d062780d0fb2dd404d88e2ea2106c480de336a881206a7421239279dfd40fb5de599cf89e2782d260e16d4350660a2b58a358f208242c02f6813de31919f09fa9d351749e07368da8217985e61ee01674fe4d41b4842793cc15be46defe73be8fb67ed4bcb502c3f63e0f5610f)))
(br 42
(br 116
(k 8 11 0x9f20fd0ddd21987a866a9854115609053503c1135244a98541c9017552447dc04645e40d552d00c1a171f41084e200c42da166ae6048164724cf8d4ab04abc6a0da74b10d9fda39680b49157da1e07a9ccd48e3ec217e8d4a331394930f91f082f25502a661f71a9886a09a08fb980681833090247e5b504279b4cc4f36c4cf82138d48a944a08a80da944ba8fc28470368fdb3e1fadb5)
(k 7 13 0x172d0242684886a409728349a3c9367c41fdb133086be69909a1ad6198bb987a8891d413525483b3f33016069e930b6a0121ffda4108f1e768e19d17d81a018041a9e6d9f4913b3e8f0b6a11c3ed760b93e7cab42abcad49012a68f9242ab48e0483ec3d6756c5187f0a19886b4007ba7f30b3e9213a675a058ee151cbb478a8c0d9d0f5610f))
(br 78
(k 7 11 0x498a21850131ead2491e06c2a395a5f3e1d8435a108062f103606039a5e4610847510d065260c48c2c246f23f3822671791c3c22bacec06bee28981fab835440711978061c4178a1a190901026320494435347435398623a0c41e3c1701a3610a789edfaba06e280898e78c806398bc5c578c05d829e4271ad87)
(k 8 12 0x172240244f18fc0e3a611f184412f0041a1a83ab47e3a5a15f5e2e70fa8a3b0f1d0ddb7033109e867598ceeb4513983a767e3140d1b11206023a108b7270323601d10331e32301c055bb084980b53065e82024640c8d814340de703432823a358bc0b090bc1cb840c2f0b095f50a93b0f5178785e3b1300c3094c64ec0e8182c3212360bc191d0642c2445298be16736b0123cd))))
(k 8 14 0x6a1c090243e24bbc5105f1c2879c20d09fbc2120b825172101bc2b70949830070d6712415350093b0a9a9fd9bc14024dd071e1ed4208054f0b908243c0d47a2763a785f7e3172104c180a829ab1e1c5a5e0f83e1e03f0919c0a1a936a0fc16125b87ec1ea1a3f0601405829a8f8b58f0ec238c0d0493cf803afaa4a1c00829658fc66a5b812028681bce1fd8ce6a4787272d21c1ce1c124e2e5b8054919cd49c347c7f30434c7093f1d)))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState (140 - 5) 279 (0x4000000000050004100004000000400000000000000000000, 0x400000400001401000000040000000000000000000000000000) :=
  (br 176
(br 126
(k 7 11 0xd1bf322e02c046bb183d322e1be2f32f013725034731cc945c0357ed329a178580c0881430b8df2650c841cd56645c540782c64442aa99be0e1ad4d9416020a358d6de20bfd1c4d6905f5cf2c60fc6bcf17f93fe853d79136c9c5b35e44ffb5e13a44bce6417a385c7fd6b0f7f)
(br 111
(k 8 12 0x1420a637213d8482e792a77c54144d6b9e450849a4f2c614c0c81b5d087bf8127310801b7dd4a2bf664b966534df3485c084e5f93d60d5a2689a26e483c743c808fe9bb60a9fc9c7cb55f80ae318cbf08f20f0842a0a049cc4200a6c08c60f02a078e0d7ba0601811942a2105e35b6ff0a1090501937880a6c087503a680aca0284302bf70a14c421232419e54d811fd49a7315990422a1084902074d632d04f0a1098e81035b2650a631096840ad81cb8fe01902014f15b1925a204029e2b7b627102060b3f1d47)
(br 121
(k 5 8 0x307b32817f03f5b23f8a64a0f22ab71e2c6086fec6028956e6400509bf255b0f17)
(br 91
(k 7 11 0xf52a82a0a12010aa0b01531fc3fad87a87f5b055367f1d470302a25028186e996f82ddf050102a80baccbf83803298ec056c462f600a9b5824145314c24536b7f190c699151286baa92b2855051540e31828a8533f1ead4092d253b17)
(k 8 13 0x751d82c35cb875941d829fc1ea2fc74b68e060160a6b030fe810153191940d9d8772a0a80aea4a365542b1e2c63d8d2128d9d8b60153991b2e13b0f170ea0eb7896c24755e82c040580a98fe005d43d43aafc743584ada38183b1531caaea10c54197646c6c84ad804945b00aacc8650fcb6ea4a2a8533a9281bf878b850cc8535b0f7f05b03998119081018f2042c972057dc25b7030757)))))
(br 126
(br 180
(k 6 10 0x2647e22ff07834808aa4f0a34956645fe1fc89a3f9690f7f09f941552f8555fb0597f91e23d057d4a110adfe83b61e0a0082e6b050c216d3de7ed7edfe3f90f0090ddbb767)
(k 8 12 0x1ae7d0856c245b6f1e932268923e0bb2c58be1e0497c21268bd1cddfc0498c8a5a3788f64a151ec2ade478943d6c10c5c54f55404813ba498b0bfa15b0f0240bbf03c74d59c1d9953fc378bd848facb490175e3d884651f5fad878bea1f4245fe8b2f302a1208b282efc790f6135e08878e86e792f9fe9a8bf3f917fabc0b9adf42aed82f86bf60b4c9fe9e82820908487a3710c16d60487a6b228b92aa83d849b825176b810f6108a8f24a07094fecb412e59f4653984a270b1f4967b7))
(br 76
(k 8 12 0x4d8187f7b1028a6703191e44a12db8d25527170beeb70305838f6205eedc2d0089b13a489b351fda9364d96e9b411f7971038eb60632348f60a34db87619995ec256916d542daa87938b8482735183365a01eb607aa938b90881031ecfc0a269b86e1f80e5b836e02ace0b5f002a23db5899338a8be5819014bcf8ce3950b4b61ea248b449bfa30917c2dcbe701467029a80fb72bd8856c3c9c3ada89a3e1099cc65a0049a3e7189b46412dc913442b60f9b0d)
(br 66
(k 8 13 0xa82aa233ef8ec0381065c27eabee26c4e2e204ce0633661390419df0bc5ac766e00c6c071299db86e050023f53fd07f096ee1031788a126d3d58f1e2f100a277080a989a3b14489cb028a818c83b34828d36e3480412e4805041f36348de8b050d4b61e4e2e120a632a9050122a0a10f277f40ab819023595c0c4da8a041d3418a4c5a49f2b585c33808a60a12ca1a03dc204938286619812b60a6892adc1e83c149c5c128d47dc05d54f2827fe30504b42a99db8053d079380f015ffc153351e10721)
(br 46
(k 8 13 0x1faa45a63a6d6c5b1a6ddc27ea0051504548f98e4d9ab856c3c2a5843c0fb71ef1c0dab8f63b0045dd4e11788541775a91f03cee9fe81519af70add047ea5a00a2f8e0f67f8e7ea1f82f8e1eb61200d5cdf2cb00406ce07c7eae01e5b186700da6dc3f00c7ed78e7ea07c33c307cc7c3cb9931a0854b08c47c50a9803e37b26ad8786826704d905410fd784c1b7070fd43f50d5b21)
(k 8 12 0x2f100c7633be31da4b39b2a8b8a93ee382e4f59b0f6ddac1722adc0120cdc085b9240cfc2f123d348119801b52dba81802a63214c1475250a60a810302763f3adb9812a7ada8b4028d9a47cec5c24df1da04df40df8df332d0b6026a414bf45b4f509c822d95d521f7e2e420d6ea33f29a87a4eb7384fd41f1f87ec7709fa8b763ba98ec65bb1e650418831090bdaf0803d09343c4da6a08fb7fbf98050f10435b38143f841f07a06dcb73e93205cb2083e6d24851dd52268c9881f74103f846a121703c9ea26e3ad85f135bfd8e6a639fa89b4d411343c7f8c00d189c07b70cf6e7ea26e644d63412d0d))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState (140 - 5) 279 (0x4000000000050004100004000000000000400000000000000, 0x400000400000401000000040000000400000000000000000000) :=
  (br 94
(k 8 13 0x17958560ae580e6b0e1e8563d750928b1e958563d876142e18030d8560e8521c87e3312717e4e71989e80931004c70787ad091010cc3825c214cc49e52048760c6441ac8cd83c3d180e4fc78f9704e2e01ea490fb3bced163d612b0ac2b45829173dc37186e4f8f5718e9b0140f4931cac31806372e3ee0df18d19142c79383803928549c5e1c7c3a98f0b2e18e830a1ea3a8c40087dd4750cb0875859f0f03eea0f6e249bf15c3e810a90276eb0a385ecc65c24310ee5c23e04030aea00175712040c00aaa641e2f0aae03d1e3a87a8fe930a3133290dd8e312b3f)
(br 250
(br 112
(k 6 9 0x20c6f1970c51ffc1936279fb54f00f273f081b5411371c0f271909196024f20464633e9386b41c7870e63ddaba8794143800cfba906d53c05aea224db51929)
(br 212
(k 6 10 0x2d0e82e6903cd20a159bfc3f6876bc703a136e02409dd2d0120a92108b7e3091d0786f895be76a0d050ec1e1ec640ecf425601c13ba0015ff05cb1a5f524a12b19c1105358727)
(br 132
(k 7 13 0xe62c89cd63a0ff79c0141290de23a0e859cc0b029fca40b0f0d04e6f1016ea023a56075c40d4080b8e121321fe93f5ec75bc41e03f401a7fc74060c4092ebf7b1d6f141290740f612b1fb03d8293848090b1d8019b138e9588302df81397f419e303090f63276054ec5c0b07d7c4034bb4d3c49709c270b1fe3751d1bc43c8293b994a481d3337883329158576a1256e4e3ae2732d)
(k 8 13 0x1ba1d00d68d7ac96fba2ff292d37d32738786f1711d81f605ad407bf37870f70946ed12ff2b00e5e0ac386e6900e5e1e17cde1dfce3074092f0f02a1a2ff0251fb5f0e0a1ad9ce5068bfc143fc82a282f1feafcbfc870f7372b350dc265e4a40111997838d485643dfc2ff9643d9c659e61ccb6f0fad2068769e75a64677cd17929012ab01c867c06858f87828ce75aff9f4010dc3de640089564a1184fe4143c25792b49))))
(br 214
(k 8 17 0x192b1d05e720a5bc474b43e07b8743595e3ade2c692ddbc41e01ebea417d06a0405c703b054102c761fc21242874e60bea31a7e8fe4cc1d512e2530b85bf5a8d22ab64156655da45c01ab82c04760c751d82c0485df87f7b128f6163b1d0f0760c7c72e366067dd4632fe8ea760b7b1d6f1291ca750b16ad4079d86f74f0b63b094200306529b57013b2010b1d2b3f2d45e07eaaa422a95f0adc33179cc9717b78949e84107040daa08c8480ca082c380519014b54f21e12d50e1bb840387072d4647f8e1eed4b57504d4300daa784db519298f)
(br 226
(br 132
(k 7 11 0x238e62e05c54ec00dfdd4010757e07021c6d412b880c74155ab98b816df0b8ec00cd8028b02beae658e6fac13f91c55170290b01810d102c22055c74004755dc4490dc3a8e810b0deec26c8e9d9586e054141bc65decdceb11df5549c15dc4177e1d4760b851ee3ed4e65241ad4e66f1b709)
(br 192
(k 7 11 0x41a5c832f8688f9700660a785c936b06426b9545507fb320b0e0b8aa1a0555403a182c3e588e830163e02c7cfec058fc7884745059fec3af80b5f04bae0a564e4084c82d34bf021b6e439bc56a0065e315f1bf102b25f8584c8299b4857ae321fd029a010d16a5f1830544a0ab8d8c5599271729)
(k 8 13 0x26f107524158ecb803b788e9681a611f0d656114d6578eb78b007330241187164a5c4073b086095be5805190694ee9680d0b08a2d8b07bac96a0d6b85e1e6c97f829b235e881ea039697f0e1ee759af3205e88011ddb0677e008ebfca39b9aedb3fc80137265fd1c6f97c044a7fa52562c8194c94b7cd201c7c3dfc34e5b3996090ea4cf5ef95eed14ceb949bc068580e421f0f0517e19eb3e853322646e2529d708a593f90f2b492718e14cf98f0e611040ef14eb0613983373e421fd04a40563c3daa78ae093985ac22458f0e02d3426d464810dc9f1865d6460dacd80a4e4200b6b362787078f)))
(br 132
(k 7 11 0x106d4591d2d47f1d291cc0f3f8e868058d9bc474ac078ad84750133fe911916612e604a5c099f331d0f51041c6bc7401068866618c756aa1af5ba0948ae17f9d95968760a6d63c4d8783fccd8795b08319c5fd02529b1d47)
(k 8 14 0x5e43b085bee968ac748714b743085fe47bf0fe117c121f717c3d0e042be4f9af01c861e01da45f37877f013c62f878bf2ff0029f35f0e0a6a6e9c2090e9fc88eff25f9643dc5f316499370f73fd0f6e135c2f7b2f9b87f26ff05bf2ff2b2712e188b4ad656e15d690edd21cd45911fa7f2129fe8bfc14ac9e2c2dc372c40836dd7c02955af5e0cd540b960bc7f02df8163f5e07b80abf602859feafc382d1798461c3719fe96ade560e7866f1416d96a0b978875a9783433435e1540a1a005ac8ec65a8597f949e861384e1214384d430080342536a9e1b830565fd43c841f4dc3838b27321d840900a224d29b5198f))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState (140 - 5) 279 (0x4000000000050004100004000000000000000000000000000, 0x400000400000401000000040000000400000400000000000000) :=
  (br 94
(br 98
(k 6 10 0xead8671d96ed681e309dc2b7479707eb61f806ea3b00203998197064ad0c83a7f2e665231c031d2d8c85b9715a103c6eb2e5225dd5ec74fc24712b)
(br 170
(k 6 11 0xc8248194918e1198ec8c011909003320093d8cad0e15a1f0c2de184a2058ab31b91d7d5c00b4281911909001050787978f)
(br 66
(br 176
(br 112
(k 5 8 0x31c01806660435a043ec81697f0a2023a928a2fe6600c020f0e10aeaf63a81853911909)
(k 8 14 0x18d8e322040c8101070128e0041e1f0c05d0b3e5b4916d1c0185c7e1c4f0758e335a0c85b1d57438050323e3270032361ab58cc3993d0495b0ff404947b6b32470f287a924cc02475011d711ac0c550ea9132bd80c241b2a99c285b090e23e24c28f6015b75c35fb00446008480e1522554cc04805ec09006040d7ec070062b923589ca18f36187a823048df191e3c58c55025ec093b02e4a16c9466123a80b88a1573587b253e89e016b810399014aa0136c6c9988d5e0a00b64faaa4a00c943aad95c46f6077f0f3f))
(k 8 14 0x3be101ee327a874fedc3f9f87bce1a879382681c09c2338325e64e76460299c2a8b8662c8e0fcdcaa1a5262f9c0323142ce050f040bac7a083c3224c146b829f8be383ac2e198e1d864163c028c8556ec79f8784e3f23e104e810306c667f6e1205c0e389bbf82a5f6717c2aaa0a8442f13b0c4a2450d57c2ac58d5f4231a87838288f41c78718e3e3d00f868b1ed6809171c9f8228380717250500a1f4201dc46f73b37272b))
(k 8 14 0x39e1cb6526208e5601c0c1b1787610ac2e230afbc008380549171f1d0ac4604a37e550958fc8008fef469f03232f01c17038db14a90441f5c038fa7f95430e6201ca6142301e1c0b8f8ea1401ee065e4645917ce0f8721c0b8dc7f8c4768c11848a2565f23ee4e284f6122b51852ef0ac4746622dc7452498505fb948ea48060483cb63a8e5f27e07e8e5603dc923d23ba82ec7876100502604fc8e530a0a4569201cc537d81b08beeea0385c6e1c873d83c3))))
(br 214
(br 112
(k 6 9 0x16c35a08fcc34601ea4111903d6ca4c70258ec25f3e103f2f897994b788c215c4252104161ed4598af2643826a43f61a3979b)
(br 192
(k 6 8 0x14adb8d560c50f3f614852763f909189fb395bad0035b2955df81d82c6906e6085546090c0db85f183168175a73296f1)
(br 132
(br 98
(k 6 9 0x1540dc70ed2e2d035878432ad9485a09ff295b0383730fa6b81054321d8fecb2e2d7b0fe060e1481c297bc70810960bd8698103b71d)
(br 90
(k 6 9 0x811fc0bc21be345f1334080bc2c7091956a07fa7d7c483007061205996368ca41bc06136e00cf6033603f92481c1a78816032482bf281c1d181e5b5f1291d)
(k 8 13 0x11834232b0060203ca43b2b1bb523536469d80cc20244080bb81276475a0055c57710a5367624f151aca3a14566890a41276460248acab60cd5c0d84a36a409510183629469d80dc7124a56e140395824054a5440a948491807719484b36ae038b68f70cdad36aee24685429093b15c7646bdb28ecfd8123306c62333f318cec19e3a34dd0f1d31c7f495b07461e1638c60eabf942d87d094c798d2077043c078181e3a5b290f207bcc83ac60fdd2b9b0f597)))
(k 7 10 0x329449ea128d62903c7224423d87c9ea76460e4ac0cb3ad80107118643d1a3b2e0dc5783c8ca474119495e33db89fbc2733f6de2005ac6d8ed08578e13d243a1091db881358e48c5ac76f18b))))
(br 226
(br 22
(k 8 13 0x1d0d08d5b0148f6c2b27c8c2b310acbe45bba00fa61596b3829d7054900a926e8ce05498d0072d3fb6e80d0549298510f166f6fa8b20683c0112a3ad8012f23db08c52b70a4b50fba00f96ce2b0946e068382a48e81729388529206652e20be4a5241701857199480a38e9f837987bc3869c3bf8af18c3828ac9c8db7004d200eb80180e9822624e5b293dbf0fc07ad8477e7181e5fba046fe0066414bcf40f07bae0763b17be6f0943c142b3749270db1d3449c8c7e204bcf6dc1e81cad23419795a5687ad846119385b5fa497e8e7e3a2fcb64e8f85296f1)
(br 46
(k 8 13 0x1347d24190395938c7511c4112be3954ccfc0d9253d471006a35a3a07bae3d8682954fc6e81a3c2b81267ba7f8e0089a53990789ea9e1e8b8ae333f295b0fc07818b67a52463ac243eb4a49ba1e08d14f43f1ba7ec20140d1e1a9fade395a408182371938f41c018e9fdb9ba0b81d247e138fc3f8507ad8024fe4e06c60f23298f303d7f6903de501076460048f8c1d545f048aa250f6bf94af378f75c0a81868282b0d606b64e2dc7e3af985a1fe80cb3a7aadcb8c21d1cc76462b8ac1a1995d8406a881aae3a13fe046f73b23973f9b)
(br 170
(k 6 8 0x6c8550234804a40977401492923074ac51408680e0391cb47e2ce5c5220464244201f35010787b58f)
(br 98
(k 7 12 0x234072d2f052930a124be41dc591cb4740a4b77407852d2fe08cbc2d1d05491ef186f0a67f46bdd2f99180fdd2b052fe03403231d054900d1d2d0211d275b918c21d2b8b2cc762f0c2272315af99ed68062d08c5e6c25ba7c526173034e611b940c0508c0cec0d511d3f0a4830b4a55c29218f)
(br 66
(k 8 14 0xb42d01c06936a032bf37cb89685be28182547f8d8ec421e15b89352474179934b713524b40115ecd1256019ac76463a3de311ea011885a16b1e2cbcc64389e83f5e616893165e6a2288a21a158c9ba13a4801192b8b1d0076e108a20a4eca29210c38184cb659c07a48281af99389a211d8052a93af99e91d68093b85e2633b2309c5232968578906ea4a204a34ec28a255c0ed4c30a04a2eae5115dc4233b052f651044ed9474fc00b0ee31fa94290e210649c53660889e19b30b2c71927ac980f056396453525e643849094387e5e64ec7618f)
(k 6 12 0x439e8ac9f43e985f56ec3a34562680c8cc48d11969791b0a0cee214ee968109483c14ce922b0a22f03231d09c2b004be50652138ad1a8e3296852148f67f7652d853f))))))
(k 0 0 0x0))))

set_option maxHeartbeats 0 in
private theorem part6 : ClosedState (140 - 5) 279 (0x4000050004100004000000400000000000000000000, 0x404000500001401000000040000000010000000000000000000) :=
  (br 196
(br 56
(k 7 11 0x1107d866f615c5c94170c8321a1087e660185c35ff43b4f31300c66210482e1b824784e3e17df9881203ab884212537c1207effa1fc7d8d8c45c4d143dafef41f99ec4bf04c347e36ae06b041713190fd1ac82085146b229f8b64d41110ad81fbb7f082f32fa9fe44c226a036ac37d490ad938e35af087e3c0ec4ccc1aa93f05)
(br 46
(k 7 13 0x15c1ac201cd47e66b84b3739fb083f1739a83ee064263d04c65c014bc6239184fdfe42f01a3ee623fe76d166ae015b42402d48da3f570021b895486b08bba93a834c47c050681bc61788141ad204ad2bea353d826090500465050de71f885e2750995c0532934348e3e10d5c053d8489a1a72068aed28f3f5b)
(k 8 15 0x54bf991c57028fdb47c708b8927f0a0eb9e10df8f87b1f07efc7e926687c7e3fe27c9451d6c3f10098f1fc906abea04f1778fb98a1504d90020561189a9260fb411f05d03ef00cdf30a613fe706285412bc05350127ff8f411f04cff25b4190b9b40b829ec2407015b4840fba087ce1852d86f184a6d0da0bc201434da3e0684cfc0500cce05e100b5e6d1f04cfd84108f61310d782afc7eb6927087e3e96c7fda49e707c7e7ee1fe4812650da3c924117457613f0fd6c94c907e761fa68883ce1f904fdc3fc953134797)))
(br 66
(br 216
(br 64
(k 6 10 0x6ddb0328b9283f4503130f27e0240c4a5a1080db4cedc7487dc092d171026b7976869f88020d1f80237a68bb92da72098061f6129d82a0d0fea372ffc307bed8156d8f47)
(br 68
(k 7 9 0x2e6b3300d92810b9087b6505ccc7b29816a453190905c133305c84008c848e109ed5fd0aa09330511f96db7f0821db04d3fc37807cebeb70935990cc263508401093f101f604eb9a8127e31e3f45)
(k 8 13 0x11cbdaf0fc88e0762ff471319ed8fc70c5b8fc8ff2449b28130fb2117f48a9a3e0fdbfc19dba48215d5e8024d6f9e3830128a04cc933b609884910c84813b7ae0267ee7e2cc420546424fdc7dd1c45599a2ba130913ff19093f106a6eb3108356d09009d76d1f89ce3f747ef015b16de91f1bfdc7071e0484d2111e3212a2018254c090041909530e4170c0c8d8d1d72aadd4c0d1ec241406e3f42544091fc94c0b8482afdb18be375b8362b83442a2f2738676eaa23e4c2bd880a7666298c84cc80084b74e483368331ed7012660489dbf387913024cc73923c97dcd73fe9e42410e881519098f0067909af3f1452d)))
(br 236
(k 7 12 0xb908c386bf6608aaab13990aebe5d05c7e368f89b3835171326a3f10f509a6ada621a28e7e36804ca3e0f8011f1b787a4e11347fbc04d551dc27ec20b8991f89a87a89ada62154040d6b066042eb6a6708085fff142157e8bb81a21ab351c8287e598847c210857f4ceb617ebfa67213151)
(k 8 13 0x126f81d247584849cb04865177d5b6f00a818489407024ff774b402a06124e0cc5495247e01aadbedc5d0991e13770be451347848c14f505c1a0627f9be9a0e1f60686601b18be1399773f04366042fff8aee05ccc1b5635810c7b25b514241422ab8342f31acdc9903e8bb9029a2286d759914c1aba190901350540557d5c420967009158f6302b7e1f8500ceb4ff2a8020d0c848f62e9f9bc274284ec65ecc8a87e8d82715088b64a09d781a1acdddd5a9fe12d582e01550b64e0d0c84a98217ff00596aa0684a882fb28081a7e1f8a87e32808987e5b254f547)))
(br 56
(br 216
(k 8 14 0x7f520647ebf549fdccd7ec359901b025a848581a0697efa7f9951282e1684998d8815d2fc2481048d836bd8501a665b8d4c42f83424aa791b990fd0c6660d06ae1188fcbdc1d8858c219905c7c83b6318d7ed32bb6a26886fc0d0b8fa7a81a0b84817b976a6d57f0a1a8e57ec0246fdb5f3505e6673321aabc2fbf04c7c2c140181c5b818b8995e0cc7974090b89998065d0980200d78063212ae0277eaf172145)
(k 7 11 0xd1b2d0094545e20d0927491f02cfcb71d64f6a10c24ab7d5b6f0d37e68b646c558687e9141b06c3d8d87e8684d7d3097e660e1f62282e992643f5dc3b0b3f017eb6c8de1fa360259c5f134505cd69ea0205e3ec1905ca82401ef8ec2e5d08a2e1266228164507212acab991ad8c750b0d0535))
(k 8 14 0x1988f71b98bcd7238d6452faddcc0f72fe701a5f1f8098fe87bdbf398b6872470e5fe407b9fb812311b024d604af9431e6a67e22e809158f0087604abb346cb7004dcb77d532dc15e13ca88660a0a8fca6055fb632bc048c9c81f623c14d79cff20f2331e3f02a32dd0247903af3f73f1450090f73323c1ee6a47a380d07bb64cc069982e1914c3404e43f065de3f28e7ee3c8e40d357f9992d02d6339c7ef323f20e47e386034e47e27ef5e1d41c476d8f1f))))

set_option maxHeartbeats 0 in
private theorem part7 : ClosedState (140 - 5) 279 (0x4000050004100004000000000000000000000000000, 0x404000400000401000000040000400400000400000000000000) :=
  (br 214
(br 34
(k 8 13 0x2301ee83392b08c250ae494b48c207bda81d6101d4c4a5a0480c5201db91898bf00474942a02a06d20180918bf85398b7811ecebe10c9d918f603fe16570338c08eb3ebd9d8e8981bde5cec8c04c1f6ee309d9187a8166b409127132eb9026b0f90a436763a5600c166185204a23a0d5c202e61a7e1785a00a12320d5c20a3fa997610840191c6b3ca08c848028c848780e7121884125203e1e10d14d414071587b58f)
(br 74
(k 7 12 0x1044605d04b7231304a0fd1b1e46a2d9c82812a6560156d92521c803231587b96c0ff568034125c16143c0f428e40fcc2a0af8b688225e143c4b879cdd44620a5c740f0c4757c403c0c8c3b918fc8078191cb87a806010e80225c3d40c8c0f2d81d03971cdfcc1b20226250177d6915c95f108cb60796e5c3d4cca404a66c21ea078e80f3087a81e5fd1d3b09fc91d0b2b3f)
(br 90
(k 5 7 0xac3a87988158798978ddd114c28b6afcd03fa69148780f291d3f)
(br 46
(k 8 12 0x26c200c8c3dcb603dc841287b82bc2104143c0c118181ee4226817a9ab1087c84d28c8b2815a9014154127ae082a9a7483ec79b70d333100f4d0540a379a3a6cc7d85b46903a71550060b421e074cc771e6048c287848c2e7671130e5708261e064674806010f1d2d94801ed318e46a1bdcec3309594a13b610a27f23a5b0f2b3f0a20f9754880e2108704cc11414640957f51c19294f504cfd6c530a8120a3f618f)
(k 7 11 0xca17f405675b00757e9af1d046262d9481d191195876708e59c3b6313d429395b0e41900c8c5fd9f53f72d8eedd6844866421c93d4ec8c3331ad3841ee0f8421a1f0ada5a96c5159a2433f08ac5276461995206dc406ae0d99898f6030d0ae1eb70a20b7409a0b77a4517496d1c13194bdcd4515681b7528b886b2b3b0f1d3f)))))
(br 46
(br 226
(br 66
(br 84
(k 6 9 0x37279b232a6078a68ee24e020530519cd11c05279aa7ac78bfa28b39c6df045442e1e1b2e20211353f)
(k 8 13 0x821e0a159380f975135dd441f855824d77174ea05c6c219f3d7609343e6a41505c060a3f0076f821b8840e1a12a6998473fd2cc7c470ed67d21dacc3c1a91cb43f5e07c29b29587801530ec1a368e6f27cd0b40107d80fb91d10ff4a9024673414d63c01d99dca919a381de8d4803be87e982bf7661e7ec20a5bc00db43b3f41b7365a2315b5f4411fbb87b090620eda411f998f641154b1053de68dee7e761e460bc41a061a83ba41ad75a211be87846de056fea01191543e0e8e4e3b8a28e749a846750024a11510f3f1d))
(k 6 11 0x7352396e1d87918470785fdb3e2b0a2e31441c747c0ca3968de004ffba2017b5f42ee6874ec3c8c9c0c96c78a9611447406f72b613b0f233f))
(br 132
(k 7 10 0xf174081ec2208fc80a646761e47610eca21d946cc768c4c803b73b0ee663a823b9ac5306cbdcecc2358eccb411d1ac2e3f95b0f05401a980636c20ac2aa23a8f2e0e8820f11c4c5b29330cc252f802d681773983f23918cfc4030f3b231ff)
(k 8 14 0x3e0baa4665603c8e3ec207d84563f20ca3e23c395256ad610570e2d2f028a383d247c892d718562388f5a5a3207b8c1c742f98e8108487b8bfcc4431085e49124fc40987af981d68620ec1c023bc6474614cac53610e9342b0eb882e712689e23251b152193b1981527a9d918367d03c8e3ee3a0e1de246601a921e06ca2928e3a0bfc56e13f12b43a568a23a3e1e46072e0fc82f2da31346f22a7a8a9a361978f)))
(br 226
(br 34
(br 132
(k 6 9 0x7abc29ccd713c4f41b708ae51d350163a8f0205a7342daab83657032f6263a03a921e46761c50b7e12da81e460d51)
(br 112
(k 6 10 0x12610e0a326a394648e5b2e04d35238c848854701909939f012325aae238425e1e2932c027127841114d53fc1f0f0787b5)
(k 8 12 0x323a039865c3515b16d40c8185e0e5a14c53c914c3c1f63672417918782e28352d1548e0da4611cc46a616d583ec2fb64d42a41cbc3c144a36092af870e85e2ff37d248c11d6846ab2d2d45e5fe5620c09dd2d05f061d49176250923b7c925c8737cb243bea4cf85f3b0e99ae646de0450301230040710c137e278774e7c668091f68fa23872d4c2288e80e42dfb4c593f92f2d4c2288e8f822174fa223e93e514144a460bcbf486048bc3e41d4b8261b22da9d95a48790e12f7f0a14434745fc28bc06a88ecff68066fc38df0d0c8e825d117d47c3d240935c044a0fd0bd4c014f52b4727)))
(k 7 12 0x56024060ff10c133e1e1496b68561581221824c67c4fe9a4879387e1f53c0bb74037d37afb8ba12da3f9f0b63767c3db47e530a21c0f8389aef19490f378ba0af6924362d8ad451c0b1580fde2d0a4ef51473f1d))
(k 8 13 0xb7494717cc3f13e8040740ca2049db7f1b7f918fa0fb005445fe6f0a26b49478700b2fd687b85e5fe0bd7cce40305e761d5f13d5e42518c3f49ebae8e563087b49439182b0230e3ec35621d3c1a615fc28d60f8adbfc6fb54391cd1098ac071d8f63b4f93582a48e8bf0981422925a95834d240c048cbc3c05b084085545dc1614714366138e5cec8c0b3081e07ad4a45aaf0a1481483fc0c7fc8dcc35806d71de49482600c4ca3936e1edac490ff9d8782601702525101004613e818da38e9f81f83d1d0f2e0325a7e20483f42104a7aa393f4471787881cb108d61252062822d1987b58f))))

set_option maxHeartbeats 0 in
private theorem part8 : ClosedState (140 - 5) 279 (0x40000000000000050004100004000000400000000000000000000, 0x404010404000401000000040000000000000000000000000000) :=
  (br 176
(br 199
(br 151
(k 7 11 0x331dbd8a61f98b22060f93d485b4d90cc33d914f142517d4dd5fc29e29d414815d1717c7909ac60981cc853733f1c50e66d0302607d60980fb8531bf8dcde4eea205b4a629a6ae868069fc269ada0999845015319)
(k 8 13 0x197803134d2282625eb0a67b0289fe798fd25170047a00a29d6758f57ec8d00f6915ffc7f97383fee77ff07b7f213aa36bcbc2104c0c01afd88a7f8f6131087a00c28478969eb186a6c081a3329922da2454c2f7b7f03cbe0bc145c030bbd9286d0307b0d03811286d650329eaea7b7f4d04d7b751ec4c2f5301990017ff004bc3d808843d7586a6c087a2f0444a7b3ff8f6430fd79007168f0b467865fd11af6c69a1153e43f7f9178416f107d83a0fb7f94de70bf6995f042f68a089ede419e181ac69a2faf03ab62d874fc3dfc7b26974020c8fd4f61d56c3a7e135b477750d031347))
(br 164
(k 6 11 0x1a22ff37a7f81b68453d0320d3d0302c083304db41319204340e641907d5f26f565b68484d0cc0c6408e583d99010706f14d2d289b4121ad23682f993d0064d991b41f605095b0f)
(br 189
(k 8 12 0xe9900c7e1247e83613e717f8b80e6ea2e127e0085b6d0b84c08174ff0842dcc8b8482b787b1595c0c6d128490a992983a3eb78bdbf8030b27f875030cdec244c008ff802fea0cdec24157c17935bcc2880232178d2bc0803864042c5e4d9900515128b84b48261709fa8bc300c321763006da190b0072e5fd1b58c050baf18c0fb0b6f0903ecf65d1b806cf11589801b28980fd637faf05626de8e1ec5fe1fa370022e05e3f4075e16c5dbc4e65e40e83a7b5b1e82e0394eb4ae8d049fbf8021ecfc215b090500a1936ad8f46d0f675035b05c0601bfc8165b1ff1d3f130f)
(br 219
(k 8 14 0x7d82e993d02a3feb07fd67e2054272dbc14c136d4ff6f30f41f8bf806bc7f4ff002da164681c3fe5f326da640168d786d010b002d1af2f00adea9ff02034da1ec3ed97320987b1333299f8e28da0d2645c54d11994c64257c1da7f8020ac2c0e040b1785e3d0199264994ff194ae3299978b83205473322e12d20f61f6d109238150c8491c2c1723a28fe13026cb6f259979007469f8f63f103574178d5b264f5fc369f8a1092349422b64c9e828070e9f82e1f065ed6c0667e5bcc01993d130f)
(br 209
(k 8 14 0x1fcba810bada12228b81fa1705c1701c0809020503486177f7d014fea610c04010d32c243d0c81f75ee1082665fc090503ec4db43b0f602430bba8871a3a82f1a1582eea0bc6bff9782c3685dd424957c0bf3a2c0baf2f9167209b02095fb10c3216456f50442625023a20aca178250203ee34942705158088b31832170396d21339e20ae58b83da19380c115d02c589a10c5484630d0048a9900e5d5c1557804192eb2898bf60b056d0be0e3d9740701471b4242e01e6447ecc8b979932172ff257901f61d2484a0640ebd1e6d5b2457a068240c098f3f264f5fc0900684092508828369ffe85e46d3d130f)
(br 234
(k 6 10 0x541f604e674415055165e62ffeb00e9ea8a3907d138fd088411fabd1e844f713dc3fc05179abd24033f01f6ee05cfdc95062c210195bc95e07d8c43bda0ff9b404a2ad474838f3f0f)
(k 8 14 0x10c2e850128617454c80ae59ed1c1207d81f68e3e8f61f71e2c605ef47b27f818bcc7b1ed96bd14391175e2ff0fd997904c4d6300e37a8a8ba2b483a07d8c40d1ded0e4177b0262e0a2686ad8061151dbec6dad04cf6127e4c9e87932811b424150065aea5140a64152f5d532035bc605ffc6d2f08657298181af612be27f8bc4697cc81a48c6c081906a684b480e5d03f66401368bc4d04c04f75e8e0682a5d6d0c84bc8af288be640cad8fc241d006328d5b00e1ff1d3f470f5fb)))))))
(br 182
(br 156
(k 7 13 0x4c4a0ea3b17251bdc860ebe0175ebed70f65312d582f7c43128f616121941fa457b039785e2766e35dbe020654c6e12248be931d8f9bf16179c979d08a20980e4a2e03202a6120945c5e2058c86f76f5073b6901605a88bf7c32d6842f232978b821365ee2c7b1b3264f92135090064265e2c923a4f502517092d0725ab52f3b05)
(br 76
(k 8 10 0x7ea920dcff51c47124bcc7dc024147ea924706612249798fbcb9160095f5176ff35016ce1b9aa38a2070b8a217144160e7ea0162c5105ddc6a48f825093d8667b191ec028481868260aa1894d237924145d6c5b0fd42410d347ea12923caacab269d81a170157d47b26c6849a805469fe87fadfe72269961a01cec25175d06a7f26f9fd8255d1ec14ff405af098b0dc0d26851d73fd5d1746bae86ee38d2f97f9472d)
(br 126
(br 234
(k 6 10 0xfee2c8e6f91d175e1be4b4b60166e8e3e7fa0ff4b4e434b7d24498b025be8b23d78e42981b0a990240dc26c5358cb4395b0b492471f3fd2fb)
(br 250
(k 6 10 0x6e9be02b49fd813765a5dad879051d81d828b845371e415ec02bc90849a95e493784d0493fcf25b169f60f2c62e8162c5f6fdd9696cff4df0b65a1ee6fa49da012af5fb69498b1f)
(k 8 13 0x17611d6c029d85c22cecf60a26a18496e682d090377c7a508fd4057d8b238f826969d8e4bfc5f05c541fa5327d8e5bc779cd0a3e11d0c090b94c940ab62ed4c8b0288ebf70a01fa514d3d8491d8c47992d3fd13fcf23b12453109a465109520b7b0509af014267a174af0258c14b62c35cd204d796c5a7d8df3fb0df2d3fb8b1e8d11a5f42451df1e8df7d124262ebc7c63098120b05024255d07f65a0b163d1be923d0923fb5fb2dbb3fd8f3)))
(k 8 13 0x1b47fbd0a1babc5d5da68ae2686a7f8698b194029994c66ec24b44ff11c24025751cff56c1745d3f84b74b404a12d2bfe93166f8030fc44ddf19092dbb2f31bf5e1fe87d242e80ca6b484b74b409024bf6d2d7498b04ddf133180ada7b1e604812de60fd114471aaf88fae14f5c1cad8d57c2404eba693fc049a82e8b3f913e51de5742119c346fbb935d4673b02606b39a89ea5339093702a131357d5c4d0d0340112b28ed1e12d27ea00a92b63b80a5e7a0485c33b7fabc7c7a036122fb37c69172ff6ff393f583))))
(k 8 12 0x7e916cf42690840eba0f6bd025ff59e847945ae82ed28a16c7fc791fe827fc59fbb7f89fe79179a0968bc1405ecaa6020c805df0b0d595ec430281c1a426e102826fa10ff49a8d47bac45a09be877c0516c343a11414df1ad217dfd4268ec1cdc1fe80e1f535f3f50dc03a280b32be2657cc5042d8ffc69e8412d0e9ba1ff8d3905f1f0be62832e2d8748b37cbe823d0420ab71a3fe2f0fbb)))

set_option maxHeartbeats 0 in
private theorem part9 : ClosedState (140 - 5) 279 (0x50004100004004000000000000000000000000, 0x4040404000404000401000000040000000000000000000000000000) :=
  (br 226
(br 182
(br 94
(k 5 7 0x17cba8e81e0784ab50a005ec2a9f83856323b2e148132e7b07547191d5b)
(br 22
(k 8 14 0x132b65214412027d6f047b6dd8be31ba11f6b78f47e45d01d14b71501ad29a0f41e0a03c144d059bbaef8c2429fc56c2289aec6590e39f5bc858b0949a028987849a6233b03c0f2fe2ec4251e83c14151284545ad2423758acb60152402a7f588c565b0f0018d950562111e9801039980e56fcf4bc8503b2a0e9fcf82b6142e987a2b02bef004923d15cfca80fa65e008139f49853ac671b809243d80944fc6f36b833858097cbbcac76fc04bd84f43210f602e205e23aba29035b47)
(br 82
(k 7 11 0x612b6d20c7a1ec1a16212bb507f63d95c58f4399069a1a0fb1a2b8b2f300641a68682b8b2f39fda309bd60395c630dcf33ac24beb457ec45eeccc68acff435ab4aa03835362c5501aaa2eb7d25351c74b47197c8f604c2a1a078e034be40697def84aa200ca28e04c5e20d030f6b1d5b)
(br 58
(br 60
(k 7 14 0xb20487e822a22ca2db81a5206aed2400b8958710d0481a521adc4771a1d9ac0dad1d07f4d1d9b6640ac6b5861a309dd0044a6fbf84a4cefb8861a309490f63b30849f825712b8b1240a456e23ef7e06954e910e8e3419ad718e801824ed3fcaa7e8e4b85e5203808260cc54320d294d3d)
(k 8 16 0x2fd0611dfd407369851f972e1b4a44f4690a2697b68783a42b6b791a85216fc97468ea384d3d84c4baedf11bae46efdd8523f98b07fd1372fc751d5d0fe7d37df470bfe26bb028121d7d2cb7811590e8b24a2fca48a2601dbcdae09025ec143d267c03c8fde83970168e0c7c712763a0487ff16048791d84fc4901c519f5fa3871012f0775ac256039b4133f5f9de6b1d87e55476106d7f4d0130294b6818078d012f3d))
(k 8 12 0x8ed31f70262504a48063b80ec73e5222ca412825243c7de1400dacb42f0f09a032d471f8e85f8fba0c0f178ca2f746a385e0bdb58c6d28da8da8d1b499f850ad7e174928e2f9f1d9fb00694b9da808545267c5b0a1fd48c230342d0fdb103c15ac168695a2d23511d2fb07d5f0a77fb4eb65b477430b68fc1d1f634553f11968dfad2b0b7992d2dc856dd1dd3441f5af446bcb691f6dc3582aef7d262c36e585ff49df046766d7d6f02b61ad428be290999ceb050dbba462b2f04db113595fc2f02426454f932d7fc4cbdb5828a4851ac74133f5d490f2f3)))))
(br 174
(k 7 12 0x14486cc3f078f4ec8eb45e1248c1d91846927e3a0218917cfb6c284f94c2df856918e83b1f8e91f0a926d2143f1d2d2fb12e1e87a325b5a117962887ea8aba3af1cb81b96ab984663c1d1023b9749169f842ad084aa06ccd357e5a1e80a1e0cc0c7f079094842565e0ffc5b2e00c1a5214b7821050f9f856d95)
(br 206
(k 8 12 0x16cbc4fb1a416a8af9fe9e83a3f103164f73691601895fc4da5a2281eba7fba3480cda3bd2e3a7e6a288162fdb7e5a45f3dbfe914ff437c94dc95095bcdbeaa34b06053dc813f3db700246008365406d18c73ff49158252040c023a4716158dd0086932491583968996b0080232b6fe22e9fc5d09afe0e4a4a93f0a232d8dea652d0302c0b0717c0bdf0d016d016ab8868d8e931e08cb61b3da3b2e28c5f622a7f96bf8818ad492f883b462d82c40cbedd4d94ff2d7f17b00d036f51fdec1cfc17dbf882d7f117d18156927c802aa3f8bfa7b8f63f8a04777f033f3d29)
(k 8 12 0x23c8f047475a7b76074b40327b9192e236d2346dbf2088a28e5826d2374f73d05e21304a282607ba2b49fdb8f64d135ac3f0e88207ecce58028a01b0a028f25c452d3f470d27f6f0203c642d0063a47168f16c050f08cb69fa2d6d00089cc8540c0aafc24193b7b3feb08d160041c2d878b69fa5b9681b68831e00b2c01130a2811d450592e830f00c12193accc02f62040c1cff642f16c5fc1978185e767300540db4be552e1fd687ebf83af92fc0d1fafc032f952d3d29))))
(br 94
(k 5 7 0xa4b617883c11dd4be4743515806520ea26097b0f5b27)
(br 82
(br 182
(k 7 13 0x8a0ca5a571611ab70a13434458a5345f210da20386a697dc68acb42b6f93fd0feaad29083b50fe107fef6560ae320a8681ade382681c3b052d8d094221e01ab64209feca5af656720367d40506a3fdeb0300c0a1a26838030ac1c1a5f62143433d2039cc0d03e3950766f9719fe8560e018697c96906ad03406219441a425f2108bc465192fb5b1d)
(k 7 12 0xae69790087e8af5bc7001219bbd884ace41f8ecd61ca3c7e8b06085e4af840e41f0aad6d20c83569ff907c36a6f8bc068187f55070fb01c9423f4fea2a421115c0e0add84c0c06b5825ede4b4152690c4336928f6020a809b58e8c89f30d898dfed810d035b02bc1e18572504c556c792d03093062d8e932e13ab7c32bfbc96bd82d03073f29))
(br 58
(br 214
(k 7 12 0x419f1c91e0bd040e40533031fc06425e2ffb402b5c0cbfdf41859f0becaa5ada6f8ea5abf1d40a810819f75bf1beea2d2045a75bf4701216e916bd8e9f948015d21cbff91e167db4293fe1)
(k 8 14 0x775e2ca47b2b05a2b6d3fd07e522b6f1b48f1829adb3e36958c27e1e3f872561485fafb8e95c588d718e85e566a0ac865a03f4ab1a0e94a385e1f8e85e566a7fa38a14352f1485e565fe1643dc39470757e920e9a87b4923a7d7e610fef65e56309f87938ad27c2f2b6d39075168f290ac00e5fbe3f52b391c4290b636142d077be2d2b6117e3f490057f57b2aab5c63f2d1d8b00a5e1d0da5e724283f98d1d491845fbd9795811610e9f8789fe0be342f2b0bdc63f1d690a2dfe6b7909f112f1f9c63f1d0f35272f3))
(k 6 11 0x392310948b61543c0fe10e4511d85ee676a0cc2d7e3fe533f0a14b840b6061f063a7e0b61f760856c5b119bf3fa9ee119c8815b0eed892228e43a471616c3feb51d3f291b6b623e1ad)))))

set_option maxHeartbeats 0 in
private theorem part10 : ClosedState (140 - 5) 279 (0x4000000050004100004000000000000000000000000000, 0x4040404000444000401000000040004000000000000000000000000) :=
  (br 22
(br 192
(k 7 12 0x4607ad90e2b0ac7d840bc398810ad8c6340b80cb4a4471695bf89de471880b02cffc018595b086e630e1596ca8160f9085fc401388882a2909846cb05031557f2018ab441b8080d7cdf13fd7c2a4cc046b110f051fc078287fdfd12f80d7b7e80261f5ea06fe35888f6074980b964ac686e053dd7a8663588d780f28070191a11a980cc8130317c13d1010fd72347f234d2f)
(br 200
(k 8 13 0x6e210126e166b842ffa6b344dd9c3799357ec5d43bad9cd7428215d09b383da7c9bf3e43d6c950a45b04c05d4a23a7fb67584d01027644d27a90e3ee1fc3f475f44321ebd7ad5415818fc4f96d81fafa158ff15fd43f17d842562283f63424210aaf45e1547f26f35107e8fa8a3a86ba048ffa07edae801af56d83f664df6bf594810b08c2858d14848523095807ebec68560e059f8eba82f80c68560e5e1c46c530e6fda1be5ff5b9adf432ebf5838a3f53e77c2bd7d1370bfe1bebf59496e4289a5b008e8ceffa269beb87d5ff0f5d49)
(br 208
(k 5 9 0x23010fca1c0745d250efa0a49ea029d4698e91ef829854a848422e9287eb)
(k 8 14 0x12eb01e641409ebae846ebf7ad85ff1353e6647d0153cd6174310a02008b84cf80aeb334045d00414ac8c4d05fac43010f73ee527a356ceb335a60247b60448c095b1588d090148fac4509e8ee8018eaf5f41d5ef58d32f23870045fb068235ed70953e40489949a4136bd104c2526b481429d7015afac37a9944c05da4d612a7cb79834afd7057d0449a2684826251717fd6ed6ba926e829468fadf37e148d673fb00c8f6c3af2e341729dd2d0ce23db0aa25711588f761c6bf589b32174942a0575cd6ffa2a5af0e6b11d109ad6094745c05877d498b))))
(br 82
(br 192
(k 7 12 0x13514b4b605d94064d130140631a68680bb69896c865c087bd6c1513664c4328297c687f02c14aa2fdf0845c0d00c4c1fa3444c0b37005554c0b056b8301f6bed7094420bdf1ac6b7b01c046b01ed63fa9f205ef7de17d1c9828a6078bc0c2f0b692b0ffc55059884caab2968130300c1c7f172f29)
(br 156
(k 7 13 0x37c0b1edbfdacbfc04b487b9beaf264095fb49293aceb35f446b1d0bffa2eb6ce7d82117a2842074f505e0209534f90d6a61f66e3ff93fc21d714c3a1f887dafae8023182c0ca51c14474071847f526da1ec040103a7c807a3932f05004531284c0d741781b4878f6258b)
(br 84
(k 7 11 0x6949042937674abc211ffa48bca4531281704929080101f7cb83d81884bedd25205ca21a1eeacb410aab1c7c21e9114a3de3a8e0ea0c8d1260cffc108522e8e06e8f1a1d2f9e904a03490ea0fbdbc128f86407d8fa39b4054180647971ec2521418a2085451e5c7dc6d2fbef094026de90f)
(k 8 13 0x2684def6109b470a0487dc5e52048122e0b9f8c184f5012618def05c46ae92862b2aa935fc0daeb38ea380ac71477c4b9df1b0a610925c3a09dbb598e77974c31a2919c9a14e38ea391a3ad445f63b163bd2e8d612345d0fb34c284d5104def510424a1317a31442e5f63a1e923e07403a02bfe9ad2df490132e1ee05c955603b702e8a9905d94a406c2574556510cba2287b4f955658d09aba10d347b65551d09fe3daab294845114ca52260eb3a4a384d5d0e8a434a6c680329dd195564d498b2d))))
(br 58
(br 132
(k 5 9 0x85290293fc18b691f1c47090315c1555f7c8eea097103a8e2491c24316d0b)
(br 102
(k 7 11 0x162fb8261410d18421fa7589a92125e3b87c099740c07ae90a48665a07a9a66632e1de14622f00c2c2f0ce1484a46281851210f900c2cb10167fe7a621deacb61c330342c098267a065e2d2b)
(br 12
(k 8 12 0x664f3585d0c120395a1c0b8e80e08822ce13012f0bc3a56438a23abd1f49006bd0aa8a2a8d871690a82c18e2630e0ddfc2615af8062a0438707cb0854d1a0a5e1985e43bb82b073b89a326732134cd14b4f414a88d668ef85c7429158e20326cc82eb3b88b83a8d15b5968332d3a43e3a5ee687fe630f165e814a8a4c291fe2c51ff3e920044cf4072b2f0051fe109347c268ff68a2563a0181c00ae80eaaa224c046471432d47)
(k 6 11 0xfb0645c38378506c0a7d02615267c02e1d1c43a390a1e923e234bc038081668eeb0a0c05869881a32c160e7c0b1f022862b80f7c39e84923b08c4058f80e0b3d45c3801072f2b))))
(br 94
(k 8 13 0xbd4c099f438bc4158fc924ef473bcbc1b0140c0db5c05bf41eafb4794050dc1c3838620a81cdfae50df65f7050dc1c382a4d0791c24645d854250e1ff829b7d8d86fb1bd79f00d563edfa01e7c0374aac7f9512338490f0383172dc7a02a662e2b2ec050f094925c01cbad80f0a00ebaa2098b8ea381d31669780fa303e0c454583cc403888d2038281cb82f8546d62aea90773d458883e6c38fb8461598984311588d7ea3f2024145692024d7ef97045efcd17cad9841328826d11bcf817132f915546d7ef1d473f)
(k 8 15 0xe52d15efe1313cc151a769268e469e98e7c032b11ff3e2fbc3e98462793cc4d231587838838890e29098140cf4c423c689a465a5e2dcbc09cc8522edba28bbdf3588a4810818454447f818b84d312f43878d61d693be4c99dacb46700f74930f161350c498084286ce04c177f2901afe0bbeae81a38e8491f15d1a5a03cbc1c51179ca2f329449e92069681c282e0315814ab969780959819944205d4f499f0f00d8a530ada0f6921b4a51ade0f0915ce2651be0111511d3f)))))

set_option maxHeartbeats 0 in
private theorem part11 : ClosedState (140 - 5) 279 (0x50004100100000040001000000000000000000, 0x1000000044040100000000000000000000000) :=
  (br 105
(br 70
(k 7 13 0x5894a183777010693d43530fa0a5e20ee46370106602a62cc944d92cb8045eac0cd642e37d889291244a59cacf05ee96cf3b8d8bfa3f37fb449b8086e4b198bf42eafe8ee5d99114371051c1070a26671314962e2ce09284667998bf42ea65dc450c8405c7f41c71110b)
(br 58
(k 7 11 0x2e185fa1de64450c15dfc7f9f1990639e1bf283e57f40f9c3012cc6e619143fb7dbb87fc525e7928c31f31023e2aa0f88fcc7d0c843709c947104f399713701ab00571010cf0c2abfb87c6f0fa97c69050d20a86024e0aa23661bc9c435ff17ebb80267065ea0965fa510025fa6e6204e3e0117ab0014f337070be1b80a59d60571110b)
(br 88
(k 8 13 0x2e45500f38002beb27bcf46004372c95801d7130f9002aa2c95976266606382422885afd28db1ae7a3ea520a4f564db9b03e6355926c9b59930ad28721374a72b52f92c4518f508936599f35a8e53c41f51e81fe00d588e968e7d4fdc0b85c683fa970aa422a5284cfe9602ec42f555110dc430c4ddc449a788585ee712f501270515fd0a28e1ba94e5141ba389e2525ea28858083914bf8526200a02bfa0b1171031010b1717f4310b4b1f1)
(k 8 14 0x6e0206e1b8fab88082fd1ff1703fee222161fdc1c232ec7fc53370133016221b9c42e02ee04494370104a2f6605c9526288dc043e42109e60227988b881b2fd629445c2c0dc0e02110b077eb93822808fa80faf065fa08777062e886fa4e2221884b938808f8bb8def6601d6ad7590047c46f70366e024e0c4df0c3e4bd68c812c84417c13042c2a49c5c9409e2c2739299181b771991207c8db894cdc388f88ff8081ddbf5d12b22908622149c4047c46f705fb3ee1f01b44b7b888c33432f701270cc1f314912de6e05e2912df24497d833591ffc32f50ff))))
(br 101
(br 124
(k 5 7 0x226c9a6040d8c8982ce51524e724a1140cdee1461f23658b969c8c2f13707)
(br 97
(k 7 11 0x6460dc041c62a59440671110722e2847cd2cf23886bc507cd760209f2c66ce962219e9c3497a4d2c06461183d88674b0d20203070248603233f310c01a1a289621afb94803cb1a50c7cc4b09811c54305c068b621a52ce201f2d38a091701ca80312af213ce848b83e221b485fd93014b1d89)
(k 8 14 0x29ccc46114ccddfc4b0cc3fd38127e6cf1b271547f1d722374e3e28604efe2e4a116ccb32cda4bdc120ca2400a28881c2280a2422c52185919b32f722424740f9dc8a4b24d9368a592d67d4fdc52a28f897807c808fcd12b10719e1f6004e4b3261673d66d2474e060881d6308813630fe2fb9142292e87e84c6447147f0a62424270ce333a29a76954e0a436323a0d32a0d8e8cd78867197f370129c5e28609da422172571)))
(br 107
(br 127
(k 5 7 0xff02206c4647c4448f902c62f10cbb3058a80b81111969)
(br 97
(k 7 13 0x4b12c9c9d2284affe258f98081159cd2be0c43ef2d2c33a59093a12bc8b879170c63a046beef4e977fe3e2258274aa581f14aa59b9881cc080824211519696f203ead2966ec613e3e2a74b232fd0d296311d64f334a9d2c8cccb10c8ce3b94417b7daec771dcb010f47e20a8e543967d01f3bfd5fd0bdc13dfeafeb7a8543d375f694b11)
(k 8 12 0x598892247c45faee330a93f36fd0fcd62661399c2705b300414ae8f881b9f137eb4865eb949967a015bf5f49ddc441c2c49c77690c88a98790aa7e61ff674b03e55628974e5fa1e8ce96220889da733a59993812d3fc747cc165896171f7703a2e09ddc3a96aa4084e6760a59126317e8bd38f8908a75306cbc4330f88ce221492669273106d8c0dccc2a9388be8bb1119e661f7960cc3edca318894ca87d5f70bdcc665dff8f88bf46606df452234e288510134822fb36590bf4d233291d4b71)))
(br 99
(br 147
(br 76
(k 5 8 0xb1309e640b0c6cdc440378a090b130304c4f30d9b839521b13cd121b0b4b)
(br 58
(k 7 11 0x18a1026e36e204c6c0157dc23020d89b8858263b8ef56014c31f34f344859b838bb0f90349b938bef861f21b99b880530c6307cc7c8bf5a4dc205a4dc240449c7d4679ba0436d38a16a60537669373040960b2c6f121b0b4b)
(k 8 11 0x17faeb33007373100ca69e2098a78a0d94c0e6f86165482c4f11b83bb8223040abee2287fc6eee0e12e721f21f980737310532fd3704c0653c5c30baba304c371104c0c164fdc3e21cabc9c8c890d9b839963309c392c87d6ec3e54c111644e13c591c0b29072f50ff39ce7a314c5393336ee94710592cd207f43dd71cad53c67d4fdc030144f3370718216963e20d20a131b8392c4f93c6944f11f50bf40b3f3a353272f)))
(br 97
(k 8 13 0x2a0d82028d8791fb2e654bb00cf20aca8766e94028db95127ee1d7361da526c60b1d2cae18b91f302237624486c760c4ce7518a68926c11b10f98dca8891ca788a39b8f73f71725ca763c654032f5c30b91f318ec42f9dd9eca90261805b14f11f91d836930cc62b096be2b1ac0adeb1ea3ca249e7960b982960283875889844c0ec47c4050b867098cf96421218b121b674b19c05711127)
(k 7 11 0x13205d697528a90902c107b4a68d88888a1e974520a5ea1dc14a56587cc4c3e2420e0446c08a3d411b11bd919766070f22f1f3116907ec04d8b2f9c15cdd29364d8a67d4fdc31d2ae43ea2e47ccf452cd8ec192b8626028568f5a5224330e83d891213cb1f103)))
(k 8 11 0x1980fa9c87fcdd8c34a543e624288088819b48ce260620744831c998a7d15101070fcc2a07e6de6dfa07fc04e4b3952ce9c1c9b18a024e00b0d361293b7e8699b139cd5802048121f21481ca84db48124f8609e0d169e245c28c3f2021bc4a034ab29b0660607c8cc063dc1980938913f351801dc8e40694031274a021675ca5399f53f703d4f11472616024e8d2f04a160942c42120021762660bfb965d0110a88690a405642c8da241b019b03a723)))))

set_option maxHeartbeats 0 in
private theorem part12 : ClosedState (140 - 5) 279 (0x50004100100000040000004000000000000000, 0x400000000000401000000044040100001000000000000000000) :=
  (br 186
(br 182
(k 8 13 0x6f4c0323056bc00c8d0f5c188c86687ca5d84c71178e2458b5550c06fee6022ce00bf8c81b8c90c3fc0d9a8027a5e0e5ea1a86aae7315e5ea1dc7c57ce1fe00e41a1bf82af385899e96235087bae70162a93073ede3981ef3bf99d0c430041a2667158598ca8131b8aaff0602c863e0447c018f8bd5ce63ee5e610c27d2c2e5ee21838d82abf84cf43735538307fe906c8f3eae02c4cce32c2de398079ee88aabe2b338e62a866282643e55085988ea3ff14c018da182c7c5522cbcc2aee855536f839f23bd)
(br 232
(k 6 10 0x258448d11a52d21ce34d342358a46e0f0172b1a68b4bca18161fb086366085ca8666905de843112f5071743f903b2523635902521f36903)
(k 8 13 0x440fd87d42c531895c12c641a62172a2b97a831711c55c1102c8d4ef40dab834c106c4c6f577115cf22e03ea3e6bfea6e60269a0c170f07d5cc30dfd021f3319502ed203cc48320c1ea646037a863043f61f50b01f3610043e662172a1143629012f5077010b0290109bf9a446f41c3102d840985833a20082f146196a187f8067387cf751ac3731bc3ea01c3cbe40c82cc346a1989480e5701dd203804c464ae5427e87c63d2c328403dadbcd8273d102cf25507f0c1ebfe3e61e4866202cc43fd2c329bd8b)))
(br 226
(br 182
(br 58
(k 7 14 0x3446d8fa9b81fd5db0d587f064ddbc6231c07e81df5be0d267c399dc3fc108786e8fb61baad247c07bf80e2fbf816266e2fdd80e089ae0e2a03dd8282a97c6c06c54095f550122a5f37531fc0b065ffc1c220b0637c82aa9af8091905e9616f064ae17c04221756038e5068aa36fe2501aaa0699a34150c069986c2cc4f414cdc7f41f63480e16348c87f80d0b312b)
(br 94
(k 8 12 0x27c1b8a60b5f64f301c5c2f1f71900437c50df44555daf81f5308828ce08d4c220a0a6363ebf3e686558f456310d20f91b06487ae479f006ae006a96fb1b431f6fd0373e05c063eae658ac0f554c4673e128542b5f12d7f53e3be28fa1f288605cbe152f70548619070ffd3e4636088261b0707a22045dc1d0c140c8bddfc3b858384304c64f444030aa053d1123538304b7f08b6cf40910d548c08c19b63e23af73)
(k 8 13 0x14c19b301c2c1102c1dbcc0083801076f3e50020a59a1eb80b550a869e9ba11e7fb43fc0083853050860a1500839e9781a8b14c421789b85e2227ae615c167a2387c5a1fe01c562300c4f3011f71908da608e28473e68600c05ae3734cf40ce99587e60ff6991b7e80c878ac3fc3d15a78f29780ddbe7fb40082c3236460f4440daa91d78013d2f735f10141feab01cbb05301190450c14f4014041cac2fdd8530105232f0420a1089426c737731f5)))
(k 8 12 0x4180f4923a2f1c6b17cd900828fa8d65f0f578110b1ac0a0ddcc340465b48051f55f17d5c1a0e1cc2a1fa07854690faafa280f6f0845ebd2300f7a7e2004fe41ee038443c7d4150cf6ecaf022239fbd0045a50c0edea02cc47e2aa7adde915e491f07ec0097888d32f073d00403bd230f291066a6f0360e0105fda9fa290f019e9ab1bc1f523738b01ee14f4dfc46020581c39e988c04bc0397aac7d42f13041c2f11b348ae02fa4432f07012f53d59))
(br 218
(br 182
(br 190
(k 6 8 0x378de8b135d8ac01e871d242187f8bc03fd5c863e220459c6caf97fc4c8fb401049a445bb3d)
(br 94
(k 8 12 0x15454d2038fe80e1f6861302a694335984c42337b8693ff13588aff431fd98c584b696397c2a6f70025ea046876cde234303e888da18015f0aabd88070aa3f29686621fa2c44ce63980601df882f8e39afcfb80e030fd12c060187eafb80762ae08ebc3e88eb8251101d086768c58f42a9eb7a7d83d008397aa1a28320cd5802224b92c0221abdaeaa21aea841c97599d40b3ff097019119e4c1b431f0aade3ff9f2353)
(k 8 12 0xe53fda490bc2f192cd8a161546cc2356f0040d0b21988ab491581657b79ea7dc788de17e7ac46f2c4c50c310b0213f31f4f91805aa9e8bfe5d3508fd553dbf10442bdd7fd4c7f43daff6f30f43f47e43e9c9163daf0aa7ade9f610dbcc1fa29e59e4509188369356f0facf5ff1fd4cde65b462d3ecbce9c5715c349e8b17701430704c620555427162b87e94c340101ec4115301ff62011b192f5)))
(k 8 14 0xd6469ce38020883e60e437903c6f50f983e61f60ebe07d41e02d6002367204504a7230fa1bb0e4de25956076f3298de1fa5dec8faac8ab2b1058e284d20e2bd595d38821e14e0e1f11959c8ab0fcd3acc58038fa0846bb47c5b76162af4e177641b690729c8cace6bc34846df02069a407811f507d4d310c023fa0b81602debe3e8e2de53c697a048fa806919bd7fda23f6274205c1a0e0134f1a86aa3e606871068577d098fd83e841f507b581657690108abe348dee4b11afab8341c5081ed63e658a84d21fa038aa690d33f2a11b045cdbda627d91a2a1dd84501094257d1f5593d))
(br 111
(k 7 9 0x7013d0e42bd383ca47ec3d05407010043f6c3f2b20087e57605202271601702149b839e8fa817f9881756bea0a83fb0b13db375da1862c1e920a806266a5e600817567f04c551b8083a7d8162c55c310ba70f7a4af731f927)
(k 8 12 0x1524e5707fc66d10d21fa11008dd5c00a361e0fab480aa917c1dc7e5bc14d27a4e220523f74e0f04f4e09c448a5ee55bd059ef699e978720f9a78867450a4467c562ee02860e008bebb0f002375d9e8372b39148fd9b641a7d81ee0011f36f3d831f91f51023ea3d02a010fdb00c39010797981f53d1f95905315db04407155f500fdb7f33b7a843339fc1c0424cf83f94c5968a62999859b11b352f3124073f83ea0a7a1e83dd165a9f60554c3d05055bd5960282566c527c1fe37621fc6f0507011f92719)))))

set_option maxHeartbeats 0 in
private theorem part13 : ClosedState (140 - 5) 279 (0x50004100100000040000000000040000000000, 0x1000000000001000000044040100001004000000000000000) :=
  (br 182
(br 156
(k 6 11 0xf930833374f1a602310b1569d0f9274cc0db8a783663418c61b31037012582435851a172a1c50c0b1f096e22105819ac87fa798d38ab4ea9d6a612760d5c03dc372ff9d8343bd)
(br 60
(k 8 14 0xebee05c178f71b14a592951c0c3e6ac628240ccc17bb94042504cfe11c50481b88220380ccc6bb94112c72c534e96e286012c5a30314c6e09248080e0881c02834b34a30a0e3d40346148fc818e853010387c4072f51a20e0088819984aafb97669330ea4dca13cf94a3015df2a1d1b49010361d110371190a605188740d25ba81217ac18c46d0c5c8724a97261c8184b25172962752c22dfe258443dd0c548c8340cd41b1a432860312c9e22fb04b3b1fe01b1e0e2402236869601374973)
(br 204
(br 48
(k 7 11 0x96572784a2554f56064f0f90e53f31b218e82208b3a9c671153adfef20906d62930514e094b250340dcc01ab95229c441c0d928452d0ef43ac2519d8da52d0c0600a2a298144c0c674b0d0b)
(br 24
(k 7 11 0xa631d893c43387c45eaed8f70ff779df6a2ac1c0d0312c67028685819024342f4d84258f8808858f8837461ee0646f30bdb01a6929ac59c630682ceca85e203dd0c16964d80b5f3fb0143dea6f60c05d19bfc10d3c3fc0ba32f513c4b034cd0c10d9d2c51b3814342e540597a85e63f700a2237a5a304212048184b67044142c3dc00b3a5e72a258f8863432f56ff7331)
(br 12
(k 6 9 0x1b189618e3d563de3628ec54b6a19c0d053f9998ce3701c320a088fcdec182199ca9ccc40317d81fd1651ea36060375e06e60dabd2886042113fb4331cb1d)
(k 8 13 0x5f34d8056ffdb26d4a7f706d180a2f825be748917ab6c24b7ceca9621fe0342d844a8c93c53a5816c68662014635f707e4dc05b38c60a1ef4a25896dfe3e217980f888858fe059d6302c058dd186ca8a36f01ee6f3a037226fb2f705e2de4be57f7bd8306710c9416960d6f10c1bdeb502f5a30b6100f8c897be780683dcbde946c3aa5aa4076fb06c1b06fae3e44f30dbfb817525ef7b060683fc051f6743e22f57309f120850c167f74e620431ea3205465648d0bc7ac19597f7036e257054210b00c1c64bd38a1d4906099880b07050d1d9f5))))
(br 48
(k 7 11 0xbee44a18961d05c96ae1fcfcd3c84a503fc8b31a32c4bd5cc25a4cdc0188d8847a74a8e43103e2523f23b12160e8bec610f887e4432f5dbbd2941b17aca96b7a20ef4741d2fb29c030f8de87e4588078f3d70f2397aed8ae03d9c07050555ef407c5542905952269c33c48067e63a1605814090b80c9516e73a05c179500f95010d0b024bd0ea9c0d5c174fab49)
(k 8 13 0x3e4362f55a81152d1d388b9508663eb2c92c5225c5abe43fcc4a35eb080db766dbcef0466e8c6f3bca67444b79b65ea0144a520177edbe7654c202c0497a8c61b17ef7b98890d2745eac609f9e19331f70bcce7df2a1b8fafee5c93cc67154bbd6f0fc4be60c62f36f95a5c7830670280bb72a0141ef40167405db9500a0f7a1eebb36f1e0c07efa6ab0ba35e9b61281674bd0dc9617ba00464031b8580119bdab95613ff49)))))
(br 212
(br 174
(k 7 10 0x1cda4726f1e407691c9bccb1f907438a78674b00858d2cb73319da7304dee1689eaa2502c07c85b08741c04bd421bc8860e20878259312c2c37b92d5c320fb21561f23e6112d12e69e1584a22858aac73a12c2de40285838aa25ab01a5)
(k 8 13 0xf6b410d69e561ac742057fc05cc4b017826b0101f25a06c64ae3a0e1886a1f1d438f70431ff1f0371ee2f91d30de886058082bd1f290c42188ffc006259c43111f0b95067171f1a2863b7a3e61a40d550117a0202d7fda41c5ea581a0342577217cc3fda2099c219082996b9692ac22058bb58f88422d2b390566203968550737b81e225e60ff98e0b311f90e6fe602c74be76c058080b02c763dc7c403e2aaf2860700713791cd5404bd46fbdb929))
(br 100
(k 8 12 0x12c6f729a184306e4d2c94085bcce44ff6cb2d6414bb2fae4539b3b4e4040b80c42823506aa126c952c594d809b989525704c35991652572365c81fab220cd8fc80a5ea2350c0a26d0404dc4db1f2c037d9d6300a720ff8ffc03588f80dbf99fd96a771c4b058820376007140a82c153c05af80a0313199b1104b7963a18530110c298580e2e58154312807ac1512e844b05826e2020fb36594b259304c13190389)
(br 97
(br 76
(k 7 11 0x5907c406114a9ffcd7361645d5c00e6c4c34210141c9b2c8195c0981868260702896860981c961b3ea6a06c3e71209896be0db38ff63e27e607c58c3fe25a34251f100c4a18098f9c481b673f3571f)
(br 68
(k 7 12 0x1b9b2d62b1466a019580d034d46c3520cf825a78f995ca83522400c4ce80da33f7419f07f66a03625047cdd768fdcae9e6c250189f293079bc04379e436025ea44afec01790067e6891ba7590dcaa4f72c8554f30689fa4f7a31f3b9)
(k 8 12 0x17a83e62ca99be40d86bfd8c603a24c69e27fb3f301407531c58a1fe3ff4e173625f7893181304ee42a1a024bdc11af3b118cfcc6c29c489d1f1b16f901b8d86c4bfdca86a2e40406561ff05c010d1f007b10d0ff97a972350ae0611c07359b07cee4347c319bec00b78f9cd80203b92b956100c0ff838440c8d97b823cb46227949e658ba80111006020985436246c2987cee41b06414412fd9547ce6c5367844e4088f882b6f019d639583)))
(br 107
(k 7 11 0x3fe310f885ee314f0972a75a64114f13cc57619696024f59a77119f2a17a81c225a0b23fe03d8d382d63ceca989980e19cb22f589518da34031f10542e4b12c7c46708b883e2063e1121171012d1d)
(k 8 14 0x4204411e5710105c942c92844008366ca744aad65fd413448471412060059511012e4260613cc475d98fd2c20297602365a0d9721fe2cf498836176365a1fe00c025bd25ea0e40a2b8123736072a6600e54890fe86c2e164053cc1f10097a8060feaec0a032a5a048026e0046e54c43e4bb00442b201c2208ce81cd8114ecd964399f5022360a5da6cb21657dc6e4b9f507350260284eac220607206220212cab011b0283968e8c81ff010880e30808bd4cc156364a2e29c17048412a79a54b9314183fe5c9884b95e52ec634e75a9c946c5183e231a70193714f))))))

set_option maxHeartbeats 0 in
private theorem part14 : ClosedState (140 - 5) 279 (0x4000000050004100100000040000000000000000000000, 0x1000000044040100001004000040000000000) :=
  (br 12
(br 127
(br 111
(k 6 9 0x1cc6c66599ddbd5fd4c07a10332a4a998a9431d06c19b354b98a872d9838a6e659aace6462cce61d295713)
(k 8 14 0x4bde92e5e25cbc3109e7a32f7a020be420eea6216f5250377a029e9641b6315174325c0f97e5c9783bd04c1f4023fa4a2109bf827122e2f12c42e888b11d5aa2a85248325ef48c1d5c06cb55c6302f313d02b63721e8598fb339d7f0132d18e2c48b8bc5cc2291889457f174d12f97437ab44be8a52fe0debce9d3d75aa41429c7111bd54a1f1199081fa0bdc2f7b339ca94435434506cdeaa501367620a449523e233cb1518e0e598fe80e47dd9c88b315095676f331075668a0087c4a6244517ca55c69a55de0ae560ec45f011b1319))
(br 87
(k 7 11 0x258d343298629ebd0e808620c69596ce418c4ccd30631eb461f1d21064122f10097a8571d03a324fd3094b6ac3fb4d3a3e1d04501096952cb444d193c4892253c4b63fc0f53c4259ad1988014fd32f73)
(br 117
(k 8 13 0x1de0d8e8c61998df4dfa6206cbc2a9e98ca8621ecfd83d692fb036960127c4553ba29ecac1a1829cc80a01455f046eeba3c898c81f00646543a5a87664ce4a8aad2515a875141b0eb1ab8a2348ee0a0aafe367a19866bb522e80a1fd830db1a180a2c414f55232178ccbd19c892e2196bb97a06bbcfb85d04d3c1aee3e028cc3d0c6f466045bd4059133bba186607ef467220365ddc8cbdc2f3bb446343cb012f517a0097ca823088c83301004453ed40c91acc28868645711332d00232198dd5c76ac171662e9e0e8ce05a51fc0b1eacb190bc2f6705c941997874547707b8cedeacb114321)
(br 107
(br 121
(k 6 9 0x63950887c43b8f80a7a75964553c1e83d950f88fbf81f11563171461f13101e6218d187d4bc2fb39fc3e0f71cc5eeaacb954b)
(k 8 13 0x191f445a92f107c1b06cbe541b8319c4a9b314b03fbc95444bc4311dc654cbd407e6363d318897883d448c53c18e2794bd2787c41f1e5b3151ca4f166cdfc945c62bf83222088361231aa87a5e02a61e86397bb183188be8a411ef1b951461f5770ee2f77d0f53a5208f78d9698e551f57236630d4bcc417b889dc7ee77836ef0d68cc6f40d8f867de1bec5be656d52dcc18d4c4b1a0aafe2798de626e02014c4bf61ecc85e1e229e03de7a30fa969461f1310c66768b1cc6f465e9836a1519897808a7983d495c97b8084b963994c25b165e885e2d390fa9d55c7954b71))
(k 7 14 0x36a4244a491b118b9a58e60d03b122e0e445c55c3ba58894b558b84f337714f0bb192b8bc571d7112a9e16a554eac2b93dc4130d2f52d4114488c0ffa35a969166f1ecab985700f11192b93cbdcbd17a9b88bd60c258c8712f022e25f2c99ab82f72f4f12bb65ab7b9f785e874649ee22f528c7a2f73310cc19808846946b8b98ab17570042f52cb88e2ab174f251b)))))
(br 107
(br 76
(k 7 12 0x1d1afafeea90ff0be6bfa9f76298a5f63791e774c5f30c53ec471f90110fdb34fbc62361be2a340a8dc0e11db06c05e8a7da8f4c0b0440e752401d4a1f13fb31112623f2128340f3a17883714096241fe62188fc80f3a366a3e0882206712d)
(br 68
(k 8 13 0x6a8b2138834388e3a6ea91e5096427189a74a8253572bbc2b0229f1351fa3bd12c022fe80d8b46ef007da3e07e2c8f502c123e6ae61cc161a01951163503316529a8db993e768366a3f7b2212b1c6a45871dd2d0161a6b2aea7fe058167177a269c252feb9805b9a5896ef0b625c46c25b8c887f84b6d9489e208ae4b9739bff768c4b6d8bfca48c12f94bfcac110457cc9f0f712c2212e3d40611a3d7147523159d2c33ae52e7c33a595f28b27f713a4a7f4b73352f)
(br 60
(k 6 9 0x802220881811770340ccc394ef1b4b9503619d7fcb33a08d2a5d3b898e230287589b11dd4c114487e617adf987e6bfa46ef1b73)
(k 8 14 0xee158ffce59f1b14237de0961fe0bd76c1111c1d248f93fb92cd67c4b0395978471f908fde5ea11cdc210701fbd240897a0ea205353bc1f54d97cfb5461bf526ee0b2f5d303c7f028167f6015f6bcd4560220f7a73ef9d06a2b212242c3fc7c2f512602e745ea37a7d20977a6fd0bd57dc0b17ab4c037f7bf31b1dc2f5936f90aca52f54f11f0be6733e1de243ba78a7984b6fd1bed5c6c3fc8e9c04684e6399af78014e9da35d32f9f3bc4bd312479049ab985f7893a8587f08afb83fadf201f785eaef9f101c1603b1771f95))))
(br 97
(br 68
(k 7 11 0xba787cd30f85633ca118662403278826053d0972a5634e9c8c19cd69d5604cd4747c3407c81f3a6c5bf50d41ef3e258447e6b113cc4f39f19e507bb61187bd080c9b9e9462923732f07a1f11f981a9e278fb08234f01a475e61f0f90038a0681aaa4e94c4603a6558f8d81a0dd561ba6b1753ff12d5f21f3944f30db9833126a0cb948ba12b0ff)
(br 58
(k 7 13 0x6992c6cab9f04b9f4f36f92f0515f78901ec4ee259131f608d882605045457dc6c5f981ccee54f35882ec5890a29e6ea37ebbb7c8f80db11d0dc1b8da589602869a91ea0f90187403ab7684b0d1f993cd47c19068be602cec7887d49d699a67fe0041c23d3ce7a01c0dd3371a23701ab2b61)
(k 7 12 0xfcc030889e63b826361a1ba780d58e55107f54ef403868e8010d13cc64190ff034030dc353cc1b01b95d180a98fed580ba78d8191fd612f3143606e36c50d1f1dd31440bc7d93a515f7890010d89088d8891a8f89121fe9e20b93c4b07f41d121adf208a253ee60223603b7c93c67cbc0680d894f11f1d224360711326a6258480c05159a7d29f0d23a7)))
(br 87
(k 7 10 0x2bb9a5823a568898674b55831191654c9ee26e1842353108d82313570308c048c94c9fb2042369e00a99b8285e215582e1885c85cc528e5ca2eae0974a029e4a37b8bd47f278648489229bdc320d04aae19496883379558c21b8ff0c45eed32f230307)
(br 127
(k 7 13 0xd2ba1117884a2e2c4dfa0ee550a25242c87210f2bfa245f143fa245c2429a2412261a3f8271215c12ffca2f106b9833b1095610e83a4805a92c55c09814c745111bc5054421201c151b17dd2b2f44642f0b4cc7534dfdc5cec85f1f65ee13cce5120e1a33e7ae39448d8097a5ecb8b489a75703657017305f2e0d202611b2d06cc464a101cae26150d23)
(k 8 16 0x910c95dcd2c1a0ae96fe22aa625562e0c912e61ba785a1d5771011192ba9cd32f15c75c41108d4c234fab05ae2098697a89617a889bc110e87f8e31200ca5f3b49691b984f0cd4eac5eac2032e6962f46407f8fc84746e6a6179cc1e9bb8a7989a61708873194b0455c0c5cd2c710c5ccdd3fbc3303972d58bab91a1c44c09024c54d2dcc0108afe62d58b8590fb34b8a7928d853a588d5c31778c805548c8192f1dc660d2b85a32460f26613c6ddebd4dda2025ea095641a2b0ccf4089787525a21dc66531937b9b82fd30340d72844ccb4198d9de9c8eac7f0b82e9e0283a28c7ab7a8634acb192107))))))

set_option maxHeartbeats 0 in
private theorem part15 : ClosedState (140 - 5) 279 (0x50004500100001000000000000000000000000, 0x1000000044000040001000000000000000000) :=
  (br 92
(br 70
(k 6 10 0xc7e64307072d29e1501e7a0f101ac97e98209819aa2217d94812cbbab85f0f883a18020f1178a7e782a0302bd20042b62c1e3182cb5a60a0439790ff070b)
(k 8 13 0xa80c7c4e5aa054063e27f602ce40f1f9ff0adaa5f61d968010700c07050138f9010bc53cd55888c88934f10bc4272c838f80981838391b11adcf6505907a97bab4220e5703c45e29f6609e766728d966e58f53fd8ff64f303d51eac25fa0a0b21e062a6a8b27f21789820e3e01e2df7669e20fea4c375b9e772e02c042a33c2a1fe0e028180b070140c1ea648fa958050586402e052e328f82838881ea65069110502e04640f541dcbf43d402858fcc9fe1fe0581987f858a87891202d16c40a028d81ac8ff80e2c9d8323b770e40304a15030f590f5b5))
(br 182
(br 66
(br 12
(k 8 12 0x1aee911940d77015191a67f6440d77a301b223e1289119155903015a231032cf010644fa307ad98337a1880a1fe832f910252fdd70147c48b671225105110760a5903770702625770062ac632c8c988baf7487ee45d7968030d0f4578c00beb44c418c89c6313486cfe83f1050bf93da02a480d7f011e77d05129e826051281afe5e8656fd8f707fa0f3c3c7c0053c941f10539004151284a1e7903591b)
(k 8 13 0x1a0a2ee2f050bc2c8e73c67d383d435dc04b31507164c60a8bfcbc193380da32cbfb8227fe5b3035dc0c07880d6419a319c0a01ac813afd005f45e3461a72a9c6fb1c83fe7dc8b2f98e7573c51d78a32d3d078c91f76c144a723e36194760a00abeacb19150a7030089854364c488788340c908029eb09f444650260aee2500b22fa0281ecac2020e2c87601c1595845e06bb81a1084d96440c1e9d89e191505509bb80826061a0f8aa1f04572ca5a311de0e446c59084760a0c8a807130a86c9af880bc5dd3c211d928d8ca00a22210ad1964641a061083e653b93ad))
(k 8 13 0xe1ca220107cf0020e161773c0b0f11647703eee16020e2f157027c46c7c1383770eeb313030707e7662a1a05807b32f701b0539598fa782f165044d9818a86836ebc14e40b7f502f553eb40e4041c0083a193c01218ee9e1941c06b25fa150443e203089290100a02ca0e00a78587f2aa784c2a0fa3eaa84ddc1304c3c7ac2020285226060e1abe228c1c078f83bada36102f89bf41d0c0717b2d19882207f4440fef1808380e8605854155f157a7bd))
(br 52
(br 192
(k 8 13 0x10205128fdca41f3097543dc13dc17543e61e0015fe71fb9489e0287bea9fd819032f00db94c63206ff63294632c37a03a0c48838bec3c49e0341c294f010a5aa05f61ee83d59fda309101307541c760041c346a83a78f801304020f020ec523f607bb275414e4609088b2f8ab2fd0947f43e41c043fb2805070a8680a44bf8c81accb806215c813c3c4320e48a1888cf5e891117707012901c3617c1c047cc2101f20e0207b89ee8b3f70143c7206b36a11e79252028ac3e6d52f98f8060938f3051fb023027ea523eea9c8234a3243f6520583754db6a8bf4ab27f62c80bd52ca780e150d83a7)
(k 8 14 0x3f5295c87f6b9d507d405026761a0fabfdad4a41fec2d7fc0baa9f60147eaff60ec36d434818aae96494dc81d82b080f50500c35fef553dc2112849d3bfc82f30f3f10fab24a4c93eea81200824975388948ff69701b934fab02086441ace7201acc0f0063dc3e43eecb2c8ac93fb036060892fb1fdbb8380cb8063fba75906e13a6e0e021ba79c8df07b9ae7ee7212854030f703dc3fc3c008bcce42507fd17987b828a87cbaced82108a842c4a0e43c41a02084e40380acda87707108860d10c430f505338f88054f01c37540159a7a5))
(br 192
(br 22
(k 8 12 0x6a8183e6d55c83b081a09e0a196443c444770280f9770d07cc0f299101071852217c18ee190f104ab202061141c053b0143b1f15f2e0c0f99d8788064c00b293c1907c8a80600ddc0434278f8b40287cdde0e446e5c37294143ea01e0e9313e444f17c858284f13cbf4160a37aa0780087f41e3d28abee2780c1142fa43c4be40787880c0236b213f540b02f11b55918f33a43ca47fc2108822212fd0050103e6fa6c8be587041c2c0522247f47cc1c042c2aae0020e1b050a80f1010b4f13c2a3040c7717e837777f01070da7)
(k 8 13 0x560583e5722b19e1b0f11f3e9078728186c3b93e92d7fb00c0e03e280e3b8640c3c4050aa78ee1dc1d3c4f0500c2b8ae3e2f77707cf1dc34042f15e83d4659fb00f0f57700ef73c2af28bdc010f90168c1f30f50d00c546e5c1c83992038f980a2b3905f060f5900c0f72084143e601acd2e781e20c818a8e6070feb2061b6a0be7820e068a203b4a4c140b069fa8810302c27cd788288e48251a6040e747f527d8a21fd5981b13921c82503419d2fb2902216210685f01014441c7cc10c45820e0386ea8772fb07888403a055c150d0359a7))
(k 6 11 0x36f2066fd0be64cb96a988216c85421f687a8299c10bb574ac0986ea82a2101acd38212e8df3c1ab9116062b59b5)))))

set_option maxHeartbeats 0 in
private theorem part16 : ClosedState (140 - 5) 279 (0x50004500100000000000000000000000000000, 0x1000000044001040000000000000000000000) :=
  (br 105
(br 86
(k 7 11 0x4dd26b502cbc0ac98020088858f93a00a4cc493b5a501a32c88082a252052205019300400b7e8e44408b6e7c7ba6175a0a8ea021d415c45e22cce24a6a8285e3432e4edaafc86abf8666e6ad1b5d6a0a0101e2222e68c0571011f106ba8414173a520f4d29305d5a70f3)
(br 92
(k 8 14 0x2205809bdc0a8789157dc5d099ac2e8adbcc115fd2fb9c80082afb84c3f4ab45b105603ac809bdc6c02ea87ac9590f305f3d5293b541fa80a2c7ab34e0141cae8380a6e7605e1f202845d7590dc2fb4829cb28383917e82b8808138e5f4411c87828135f1c8b3d50778ab32703f7aa27390507110220adef2e779cd2a0330143e41c1b97eb8ac80846ac37b8720f01594fd007c8372fd17b99ac8380ae202119db5)
(k 8 15 0xb1bde94015fc23460a9fc229e362148372959011c47c400a1562365106ee26f7590199b80ac83e25105cf00e5f1a50056403cff805be6441615a738d3e1f442d70f903e444be4e8010b5f35f13d004e208a184f460fdcf5643cc6494816c90fa8390053c9ffa7b879e49487d4f727dac9e8ffe993e2b022144441456e7a44041d267a1fc51051106a0e024e288deeb20c8a8021101f6c010ff09cc4010f88ffc8879cb8159d0aeb4010a82ba633c1c221533c2ba75a7a5d8d3c9290f4e26f759052020f405641b05cf084543ced4292c8be27a00831c9a50013d52bc8439155c3b573)))
(br 111
(k 7 11 0x152fe5a04e173e009e804c6c0c026a3d1f610d4532d104523e62008f237a5154522aaee9401019ee18fe37cdb5004a731802623e00da801d3004b403008f9e8260ba063676510c862328025600ed8027ba6175a064f22ccd53b136503008650306f020201ef262651f0bcd7fb)
(br 99
(br 78
(k 7 10 0x2208bc8b2060a84414018e8537a0e07ccbf20e0a8440c070f10f57b06d222454220a884220a54822c60e6604522153d02206ff60481503797300359150572aadcf0760b22bf236448440798c90f30bfa607cd7d9f3a7a5eb21e83ff9ee98050f39d2f290701)
(br 66
(k 8 13 0x1512222060127c562f80356db3d07072d5cd0039a22d9e0e4e6a3a00444db138a67a0f0600a2215031941c194141c892b818073d8369194138a818f88270dd9e52149c867408de25be455918a1ff116f914141c04bc2100ff6117e681ebf8a99a235a0f887981805fec1b9d8062a078805276a8188845114cb2856414540c229640cca0173d561f202175141e9c9743d0f0511075f9)
(br 72
(k 7 14 0x3c4a101f0432e2c7ab2088cf544a9e93cf98280a996c3810b1d91c3fc03a849e5409e7fe2c8e3b620f70c7cc07037149167c43fa0e0201e7cc07c1330446603809380248819c47c4bc00fa65203ac8082957a943fccc291f101fec3d532c5ec3595f91ff00434828075c018900588b58048ba1b95d8eb11291f17fb)
(br 54
(k 7 12 0x44526a90050b9f004f58400948b20025b2252afcd0165983078804f47fc218ef3ee0e08891039f71f115e560141c028394da4f60c1fd0d6ab0f943002290f983c8e2992588b2cd830295f707013d1ff2f03c40b010039e152d17805ed03b63046040c025a2b0563601db03c49101e302090a858d80f111013dad02a1107d64c147f03652220b446bc390ded8180f11101cd7fb)
(k 7 11 0x6e7f166df6d53b8880a0eeb76c3b5697980a83f58ec43b838ec143fd7e4028f436298d5119143c31fc8601004771f72f300322a90ffcd254038bcc0abee5f61662c1d8286c5e62c9fd81fd011d959c87fafc8ff83f9085448eaac4c2207343b5a22063f82f73aacc3d1bad11084fe659302276bf20a017fb)))))
(br 117
(br 92
(br 103
(k 7 11 0x50fab183901cf1839ec2088c2b14518c24df456723e27905cd114fe130143602111ff0722fbad1dc02c58e58c3fc0bdf8f3c010e58da5274e01401cf391ff2d14e1f1a1229fcc1016844c2c8fe8aa07ca2b488a7f508ab25ef7202099aa1e9a49c14d55caf8d505391197)
(k 8 13 0x1141e63fe20476d43d975901e60abd244ce14644bec5ddb97271a44e2e9d4148a2e87d2eac92e4e0a2ea28a80f596a881b91f1c10d2d591159ab0203c9c17c3e820f34fdd597130303307e8ea89719be9384b8f74645a4ce220aac77a0ffbb99e050f983b620be7ab34e1ff0f3022b495415dcb45c8e41e3d59b50fe8a348f980f3271d0d25f1f39105f9d0fa8f986916b18776fd658cc3d690f3d518c3d0f3270511430b2ce5d2d467c5130cc336909d9c54790c61e243692e99c4406cdce4c5218ccb5515f25c3db5590157))
(br 94
(br 78
(k 4 6 0x43ad1764ec8888ec67876cf299de33d)
(br 66
(k 7 10 0x9828530993af869271e8e4912eaf81793dd87ad20a22148e4750d8ea1b8de7a457c37b7d8273d6905010947a3e93972150f41ec187a68938fb7d8784fd05d50304ece0d8557d91052887209c7aaa0aca22766297c19c6c3c45433e281827c51b84537390157)
(k 8 11 0x6a8e427c8d754d51c97d979809a0eaa7e81826351483f672220e6ec9229ce4ac2f8188ebb1f531c1b80959ce6ed8637d2b82a060fa91ca70e948881d9d015a21e022e95c21af8ba72223b82c0c339c80f68fe3e8ba6763176a44457150165f370135270d265027050172d8c3c4440de78aac6570a594045f1003579a2f8827abcd8f36100f0527558011f58d27c73a2ab543e6be74e10c65adab1ff3d)))
(k 7 11 0x48813a70f302f8dfa0a661e619da889520a44a7754e687983acdb5014302c9a938f40c351e8ef9a02008544fdcdb5570131b030f444591c88a4e07f4fee2f9753d01324088d85259013d1ff1c67b4e314352c8e76f34a70dd5fe48beb6d56027a028cf9f1317d3e3d1106e6a3d01279765)))
(k 3 6 0x66272f6ec440293)))))

set_option maxHeartbeats 0 in
private theorem part17 : ClosedState (140 - 5) 279 (0x450004100100000000000000000000000000000, 0x1000400044000444004000000000000000000) :=
  (br 70
(br 92
(k 7 11 0x739d30e307389ccb8588cedfaa10b0ce4e808585606720e02e34649c9741d0c26c16974a0042c3e858789c4e53c3cc25c98a51a5279a008d22272ca0e0e2ae020faa84ae061a5a01c0c2b4018687abf993b343c0581f23bb282c1c04650cb2e0e22054340d2fb033923)
(br 100
(k 8 13 0x319324c623e0a8bcee25a3e64c8c890cb26fe60d897265a0692c752fb23db2bc5a6a4985f51fea08f8014123bb07c7d19c0bda467207c6c1f0b24c1a8c64c7c0fc9e980d0b12e4c8e8c230ea46165f60d67c12cd5db26275d4894f951f0344b932d05fe52391dcea5f646be24e00a6a1ace8f81ace8fd7946344fd40dc9290163e02c6ea912d317d9cc58364fecd449a75f42e0d4101a4b932d9b138e6970c3305867abcc5ef863e2d004cd8c14cf8625a0a52c4bc31f930e4258864cfcc0fa9484982d29ce788f912c9e4cc3462fb23cd)
(br 88
(k 7 11 0x3fb9e0eca3293c2ba3d300c2b819ca5c156e85d03ed039010b5f3055268c8c0580c96474a072020fcd9e020e004fe79e064b23cd12c3acfa724a0b17388262311216529c8381891010940231828b85101258a20db18b858149b80a44d30b055011b05714f08923938e404514c99cc62e289a489170b12dc41503430f3)
(br 72
(k 7 11 0x3c42c0085818160042c1c420581e280b030f90158104e2a964267a2447c97d84a69d79ba85803cf004258faf584b0216eebfa02e252605bbe2821050a82c0b02ddd27461f28607883621e78862a4218486bfac50b4f)
(br 62
(k 8 12 0x3643e5f3078d91fb034224bc929003814504a563f6720153f40fd02dd80d0fd084143c3aab8157549a18ca93599f9926b3b10843f35897c1acafe600286059f9ba81b665f653b6068069fc8be45fc924dd8fa85676b759d760221ef92036bf74b30fa9f75fda0a734a498ac2e8985434960686fa10543694727f6069667e629e7c182194f3c05a19f9ba80d07b32fb1940b0d002ca2105496010b9312c7f0db3a327)
(br 182
(k 8 12 0x82221035941c6593054150d0318d6622c9853390eb43a75e06c1858060b014755336544e4bec9301c4407499080e5c288343e4018a80de514d9c1ecc0060b017d6883842035d770041557005945d0a86c9d182221908150d0301a53a50f84305299c8580d05b78864487d42e940b392fb4bd684f01d94040380e22ca21018f83f321150375d03b281a46c1c4c2a061a24bb43ea158f8e40087c9846883bb8962980c9d18020c41ddc57752fb0b5f1)
(k 8 15 0xb29042521f5078532e3e09f6ba0c5dd6693c501b662a006161f2775997d80ab1858baee01d98860f47c9be4dfcc258960d17d8860d2997c85926ca82057acf2dfb60187acd8ba2ff0a6160341378bea0083d7740f53f90f1bc7d6ec4fb2847ff559bafa80379dd006210ad7d42b7f9a108407b213edfe4129b8157d5f6bc00514dc4c80cd822378a82f69c8029c808050aa1aec72420a71ef36218340153395d8bb4306966a65f6298e5761f52f90bada5)))))))
(br 66
(br 92
(br 188
(k 6 9 0x11190054f0f95987883433b052c358140e1e222760c70a1d38cbc1cd51788b280230684232201e69e19110571)
(k 8 14 0x358acbe03cc74152fced886c479947c3aa28e1acba0789c450d986848ac51f29f21eacb5e3e1e12cece20a8795d2fa883b32a28ca1d1b044be2b51d307408aea88ba5f0fddb0561b3717d56751c050eeb413d9a931e65790340f112c34eccaaa06b35c62c038184e87a87512113b00a09b7d8386fb0711650df61d07ab282277da3e13e594ed0d83e4ec3bcd03fab31ac7e25daf669dd69187938031393b5e8e12c0600c54fec0125944bffda1a569248b1397fb43c0080c351c7c0f12fac734097db16470d033161e63b72007161e6005af3bad07a81eaadcd23d5))
(br 96
(k 8 13 0x9e03c4ec42031503c4062191002838880a061e0340ee41947f40220a7e21fbabb307129c80684c0f05b3318194e685e01c145f0f72f88bc3c0f29029032f0f306582e681ee3e1d8be2f87b8f87dd8dea2cf340d1f0329addb03c41107122a90719ac2698659b2203835dc0594328390817b9decc9d19050f2322a00a26150f0d0301e24a210cf151907d15b30d03ad01ca980b281915194511905032f27)
(k 8 12 0x28c88142a9e58994475f13a773513b54147915191aa4591ee53a5a1a077276a8657937d9dee6cc646a84e5ee7fe1dc643cc5b539a0e5a66f965072ca6a2580cac17388e202818c82aae2c40cec3cc0300e74034700cd41dad19a018d43ccfc4014d7343eec014658a060ed68688c9957f465064cabfa8e0fcd29db00c0765288cf116e452020a55c3296be00e833601d0441c92907963415d8c6522233d9413190305144149e429051903158f0dd269113c147602a4c124147dd3e220e4ac050be0e6e1f41f44d40594328382a714b8f033220266a322a0cf3565070c72251190503272f)))
(k 8 16 0x4106a0f0fdc11421e8a0bb234a0cc236f004d4dc6c610d600cf8d18d41e5ea62e91e2a2fc8687ea7e8530111e8abf22f4704400ae802d608d0b980b0707da6c3b15f98b15ec223096468f3f107dd8468b0798ca2f0708c2c715f904c473702d152c2faa12d0425d78e7b64608cfaa92581e0b17af478468f11c1fb6fe65e5204405d09e52c0118c157305a5232e405298fd80efe6004dc0b4a5e0043c5620a8e2220abf27205a9772d522d4a0158cd53ff354d41b12e3cb4c41f61731a61e63340b0f329db01401b91cd286e1fa93f50401471075431b88047f4b298f2f95)))

set_option maxHeartbeats 0 in
private theorem part18 : ClosedState (140 - 5) 279 (0x4000050004100100000000000040000000000000000, 0x401000400044000040004000000000000000000) :=
  (br 92
(br 188
(k 7 11 0xc82e1b5a2064441c3c405170f30441f2475624411054f01e63a322586b882f99e8a020e13c3c4450733c5c9419065c47d3388abd25071165024710c891671f4ba0a0e2230684c1254b3b)
(br 196
(br 96
(k 6 11 0x3b2ead680db301d62d3162af11f883c8835941507e322ca069da08bf9e720ac87a82fe7835d2ca59a7)
(k 8 14 0x1a60347edab3a0bf48bce3283f6d73a1ea3c8ca199dbd17a0a0359c0701c3ec16763c253584b1e62f71224bba01c225fa32a2f397a0fd823aa03c41cf2c3bd1c6577408ea8bd2a0141cf37b5e04a59be818f2592ab38382a231e5e6255c4039ac3d407953b066f408f1808d08297980e115f58f00ae78f32fa8006f43f684bcebe747dd042ec7884f1fe4701165115a28f3ab7387a81f2719502857fead3a0e077b5e2ac0ebfe13d94285c53cba225691e0fcc3d5971403b3070505e91c1df401d5ecf3b257c070072fde70f559ed0cb7a38b552a3680ecb7a32e98ca32deced78bd0701d9c2201e2d159828397d8285660e0a5e65f59d8f411f))
(br 200
(k 7 10 0x68031200434008687eab84fa701a831ed6008742a0d0f124c2a1da080d1f0ec3cc755601d940f13bd311e0a87eab80220c781aaed606878ced8806676d83f40d1e43c400869bce8ca91194098f0d2f4547c328ca1a3e0c8798e8d853ce8bda7db07ec1fbe901c1a5b1e82015258f07089947c069947c3b0f31d51)
(k 7 13 0x12a8996d105118057917c2fdeed8010732c785f0fd02c7dbe8075f00c0705d5cf08dacfc4008489ebe27c798e2329e42e054ffc66f44fd5c309400afdee480d033880e039580646cb4e2584a9f213c141afa07d80c9617914457c4b18c64263e743b3887671e900eaa798f13a4eb5c789d8f95e704c3a6099c347ec33a580633a8acd7c5515bdb941))))
(br 102
(br 94
(k 7 13 0xa93041c9604a854c4101c22651f512b40d8382e0be581e3e78a3f661d401030732832838092c608394c0c7f4c611ab401e28fd9e8807653900e020392c1dc1c8f751f031128f0da1504071f5159af891070d9ce781101a090a1d47f40fc50446c7d2407f14c606462a044078fa487507881e88380f1110c55a0ec61571ec50307c15c507d8aa21b07b305)
(br 178
(k 6 12 0x1080d947f41f63916659a4cfecd4b349a086081bbaccd20d472a21f6932fd24cc2648060e479e0a12cf31e04c0c235604c0cad11659108c962240f0465090d)
(k 8 16 0x65850d70f36f0dcee6a0f02407772383c7c3b8182401bb8fb80ab907e08061a28a443cd063c8f1951eb21880a91116cc12ab8f35238ca329f5648e4e0ca465fa312ac07e97fc52d1070a9577f25fa0285514623e11406460b24a056505ef231e62821e1ea3b8ef12108ee4f118c7a8805e70363e4e03079d9ca852688df0fb34a4d920a6a0030f3158f470462a8f00bda1fe470f035bac8b1ec90535055928e7fa114f21203c3d50aee5c814840f03cc50aca00f155151bc6a0a1e6114d40db907dc08a88f879221ea28ca98c7a080a23012475665391fb)))
(br 112
(br 78
(k 6 10 0x6824b0418b494c20e7752318065903e4ce2a0e0398c355c389782b529e01c0761189a86b2f71896822114441400cc6f4111ffcd7ae3f74265996d6f2821b81e6f3f72746f3f70f55919)
(br 88
(k 7 11 0x114539113cd1070503fc110053c2f8083cf9fe9a86233c880e2a1e60ca4fa70062a1b922cf0701e7355914cb21d9de442aa88a80aae80b66d10305f1fd250280e780153498ecb224c173c3ff0a69f2b93127e0e4407028a8c81e58c144437014f41)
(k 8 12 0x54180191189fed19a8a20dd19a212d9c8a0c658198a7701314100200a98d2150d604024aa23e01e22aae9612231045073fa6b46011a13ff9ad8e450633d7c00a7ca4c142a6282320048c82a1a0a6a3f61933a76cfb79da8e044023222838d602a289cbcc051fb3501e68e157225c8fdc543cdbd3ec5cb783c04546441a0a206010706444ca0a6b3fb46144bcc4b1dc079c9f172021e6de0f5961)))
(br 182
(k 8 13 0x197140c7129808f2651706e029e0c80c033b025d51f702e4a012b650704b010543c4a73fa8183803073b1a24a0f8880a1c9b8af35d1010510705176527c3a9940c358e8be5e64b328dc040087f5666ffcf29839a8261c80958cde84200b2802061bc0cfdc578782ff393f72f01a29f28082204574ce76210705f3248f9643c0ca3758027d593446501ac87f387a83f137f8f8e7545695c1a060220f9e0d0040a8a2fd24c8a2fdad65a700ade0167f465a7a3007650f1f01e21fa07f4054c070539bd23)
(k 7 10 0x248f8be392b0bb28392b19274724f0bf5941f00a1e214d9404e6f48c230e839230127978ab2288a3f75e27eea817570075e13008c8029e7ee0382517245c53e9c0708a3f74187e68c252fd3b0322a2b99601199103230f3)))))

set_option maxHeartbeats 0 in
private theorem part19 : ClosedState (140 - 5) 279 (0x4000050004100100000000000000000000000000000, 0x401000400044000040044040000000000000000) :=
  (br 94
(br 96
(k 6 9 0x189853dc10c1e9ce4153b98c17c12ca030f00af4d7878fb0b687331005190ab783d8465a7a3)
(br 102
(k 7 11 0x7fb9203c46cc62b6f03c6a429fe85fa058d81435db1f6107c17b8fa38ca7231b781507259dd260546cee3fa0d41c070a9421682c6620780a0b3503c03858220a6a005866bb6311f612f93a43909d1c1e3e2b11c6315b7c286a3fd18c6f517cb55723ee0160217b9e906c4b8f0f413195)
(k 8 13 0x187252a15ceac623b0a557e4315495661c318e549c630729d5f7a730a54354be54400a08785f26a2f8be1e204ae064e80a080659888be370bea3a2026b4f1e078310c47e4bf4111b186a415933510c8a630440e4ff7276e9c250880b35238165d9fee4edb0e1a549c01e780ac632b082b8de7caafc8384706216026a4159302b274f463acaa08c10b1820492806a41593a301615933ad39ac78c20e33ac307bacaafc875950073531a3274b)))
(br 70
(br 96
(k 8 11 0xc50b532583607c850c110b4f2cc349d1bd642c87eb6405a980842534f390eeab3297e819a1908530165cf00107652985d2d68cf2195c0c72b143c42feb14040c0f14f12d0c52b9542529c80a9858798532783714530053c1aba06836962a02abe62ff39006921e078022fd39ed00186ae87807298a6de602735e1e54201ac838ce2ade4e164ae010303c4c519c1c0c4b4310d3c2258a06226bdc67d99301530b0f3a3)
(br 92
(k 7 13 0x60eca318582bb18b91e126820d9ce7b2838e603b28696839088385c0b0022f32287cd638a064b0721fd0b0a8bab87204645c45f0e4442d3c3cc0b006730d2d002160e5a43a0ee28190c28a395c5c17c1c39110b0232205714f0f395)
(br 100
(k 7 12 0x12e4c49a0ce8068968263265a1a857e99a8f8b49c01425c998d2a753c2598b553a1a054dc910864d3c1a6a2d8f0a227c489c06ce800c4a7834d63c7c270b922330d2d9506597cb2ea0bfb75e009b25da53fb4f1941ea1a6a316442193245122e0c6443449909221b1e823e167643e928a83501750d903632746326271712c312bc98c665910d2dc3)
(k 7 13 0x498913b808580281004b2be0068cd48ea24992616960a20e029e24c1ce34fa7a5444b886343015c4448f91f9817a610c444993c4d45248859ca67e2ab81d189147808ae072a0e0555c9e2b80c160e058530b4502a16871218c540db18597c8334f0555c070860633890b95170f32f))))
(br 58
(br 68
(k 7 13 0xd51fb186de05824229bf9f45866a0fb87a7b9b20589fb43f98fef6c331fd8750b7f3c3139a83c012c61fe0c8fb9a986562580c4e1e6df4a6887ec2284b0b04aff3b54d41e4362522038d989199b8fe6f3b66c9b3ba6f3653e41f63e74a19f9ee40ba1f61533056469468c8dcf480b0dc4816ea024914f9a5d5c300725c4884910b1f70f41)
(k 7 11 0x1537ce7c494a23b7cc883312e44053c22404a6169163012ee08a2489032986885dc9a26a0aa38397d8238aa082b4a9e2a205c2428acc1c44028a22a1e24b8f2443629b183217b30225fa791e53c40744a878d442c9c284b30ffed0f079859a0f481dd441ce40aa8a3938185eec35c88a8939735f9))
(br 42
(k 8 15 0x47208ca731f15839bce4968fad91b2c61fded078910d81609630ff03486371b2e616090221fe5f1ab3fb03fc03ab02dcc1f90f53f935114630ff03d41fe048fb9a8ea008395b79a2069b82491e90238a109b8429f0f21656c6084dc123fb0a0630f989489b20907f41af2663f21ea218dcf20842e3f2aa688061105cc61b79c51b85b9a09882d1ac7848d6922123fa03cbf2a95d0cb7d90a10d6c9b29cc11eb447850b29fa47ed022322f9359f1db5a3e569585b0d285a00e669f13f45fe196443d40297f93f43e60287a9fdd2802a7e89e735f33fb1f351263cb9922331e44c7f40c6fb0fe88a098804b12ca1ea1880aaf1f733561d5)
(br 80
(k 7 11 0xb07352383c32a3cd48e0f0f501e9ee1f01a0a87a7b87a8fd8dee9124464707818df617eddb28570a24f3c07897e8b594c903cc4776472bc3c2eb46d801e8eeb782a8e1e62d0c40bdb1bcdf61fe04aa40db30f5358fa50a507a91878ca8f35d5)
(k 8 14 0x1dc19817a5b32fdab10aa21c8d8580b632cc663fa06607570a2cf3c792f8243fa4f30bad19e2887f42eb41cd5c2eae482fd15058663601d44c6ee08b4a07671e1e63781a6a01b1e821e1956433479a846410f0f5105921e4c18f41b903d5920683d63cd4350f81ea3b83d63d043c7ecd976801771dfa4371ff87ffd2778667ff930a0d9dc109b9e64e3d0400af8ab2fd06eb8eb774f91bcdae1de6477070af49ae59c9dd24d3e01879c7b780708e481b3349c79a86a2acd447da0667ff0a00ddc3d5043e940f9a7ec650fc28661fd49d2a0800ddc3d48c0f501e3d043c1983c3d44b8f35d531))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 5) 279 (0x50004100004000000000000000000000000000, 0x400000401000000040000000000000000000000000000) :=
  (br 202
(br 74
part0
(br 82
(br 76
(br 60
(br 164
(k 5 8 0x26b5876ad0beeac00a2a68c87d3b070261a214363cc4d8c83725045b3f5)
(k 8 12 0xba23574aa123383d84828795ff27cae9fca48ce2a93574671ad74053384afa8ca1d8493634fec048299c790493634d402848cf1a0fd4a18d67af3901ac95d15455090c6fe675d5f50ff2ab1a0b8f6ca17d5740d6c0900e4a55935fd74912289a4a38120d86782ba06b6c6b8d0cc10a1c68759d9f9fa84b38367580fb2273314475eeb381765258d5507964b18035d50bea29563b032f22e0c848d89db8128499812338681cd47227f9544a8e5581a2289adcd43f0d61b28ae84d251f9c02406648a4981c990de915c1a0658cec0d0c84c187609c9419b))
(br 84
(k 7 13 0xa20deca4a1202595ec3abd82f775048186804dbedd4a209031900c0999c25450f50784a8eaa09847154303c95740485f56f450790812f60a2e00d09657b2840a145ac640c0511fa5ca2e3bc0c2e0186a3412a682e0a868187a9c847eb0780a133b8e049ec9a04865097b05008f6323f9b0ea0928a4857092887a801849989a2281809afd76b19bb)
(br 48
(k 8 16 0x2ed6e3598d322f19b768420498d342717350095ff024bfece2ea34fec6a33814034beb42ce37a81c760b5e1e007433702c680e4d137ac13268786e39380d6709c6e3604e12eb371cca2bb1a05c6c8a276e038515ff17881c7ea4f763a80f0d06d75442102d345e213369207f8d5500d7400aa934be1357412bea28c687f550359c3c3f44680a284d1344d8f10f46aec580902e34dc04c340e1f4206d5c46bca8aea4938ba1b06c4c0b1457634068d83fb07c85c69fdb85775049b33a1b06c021501c95466d1c51679625706dcab1891348deb1625fd4d0151752c52259ab821469f989a8d17dd3cc8dbf3b151630f5)
(k 7 14 0xbb26c34bb4da48139b47016264d26c0426808fb8134078c51ef1743c113f99d7d49d6e024a21b362680b09c50b833134a82f06321d85c1c13f1c68fba49a81303d1a5f564a3db82628a3cd9f813b75d8a3360b9fdc831d4a3de1a0bee0c072f91f73511a13b74d9f9363aedc0f9b3f47bf))))
part1)
part2))
(br 194
(br 82
(br 156
(br 97
(k 7 13 0x2491d1b8630d460ce4e1f61fd0a24f7ea3f2623a462832563e4258417f68e0c0097ca38e81fe832fbf13d406e1ab46f0feafd47e401e3310190900b7c91c8de31d0bc4bed42f10d83a838e8eb26028d1f)
(br 121
(k 7 11 0x47d8498203ea472e109050f605091492867ad952120a030531a4d8a909057525170373fea46844e12079e47b8203ce199c109c6513fdbc664ce13fe843c2414333281868179c9320fe1c107)
(k 8 14 0x5fef82b04670100465ec1b832ce2a8322ff67e10153136ea4a01e755726c5c94a11983a5b184b61aae24dfc65ec5f17c7e30809475b0d5700500ad9fa8a982fcd99c0433afa046c60cd814cc1c0c028bca16b142d7821489c1705d14aa0a12f65f8093593c68ea062a84f1a72aa5d45c946b0aa1a123f8340c5f81a9f23fa05f421f2604b780a9b28dee094e10f170c81c6c6105517608bc4144a07970740b84e48672ffd92d04a2f6a6603b7882e0280a2f823aa4c550be4ee10517098d3b)))
part3)
(br 58
part4
part5))
(br 170
(br 82
(br 76
(br 132
(k 6 12 0x6419ad15c570284c4419ad0a28e5ee1e2055de41303626ea3adfad42c00858bf0b1302ccc01577b144760c44c66160e1ed94510b0d)
(br 117
(k 7 11 0xfa25288ec0f1458a370fba69a8a221154ecac5120e0477a55451efc23a68510b33d34cf09df4673ea6b6a05813bd06d5c010ff85c08ae1291dbe16ea078bc44aa23e0cd4451210ed3fcaa1451451634d2d)
(br 111
(k 8 14 0x920f50f75031340472818210513404d47dc0f0f60a6a1d60c51ef2b0ce6a2b47bf1343d939041e27a815d4a25891c449383f8dca511f73506642288595da862936c436136c4611b4711262d885f19121ea1211efc0193e509a2682c06c4588583d4c42f891f2bfe550b1b751a4360106b154085816029aa23e1358c4d5d09ac60f2ebc87b090d9449c42a6808657b012ce8521055b00c050640ccaf60486686010284252df2024ccae5115e6614570189a0329288320ac63d8e44740802bea3651672d)
(k 7 12 0x15c4d04c0f0901e121ac25047dc0d9d9588e15f2946fc04b2ceb2e0111c823ee0995da8093b0255cdf241853921e607744e8a2bb38653b632d031026714ab800b94776abf351323629008820a5a5b1302dabdf72d725ca058080fa1c12b7b19))))
(br 176
(br 111
(k 6 11 0x790f24f96be2adddc313a858c6653d8a113210f675708982666061203c4d022bb986bb7a4c4d948518858081fd48b695407b6eba05345b8ef3206348286b4da115)
(br 99
(k 7 12 0xd66d3c805342e0b462da6b0305d3cc240b0a82e0a7096c05150c65a76024b64c4c498095ba90604d266903024ec9a5a26adab8be0907b0399006caf21ee4c044c2a04813320244c2ac6708f6b61e0b0533)
(br 117
(k 6 12 0x245c2b1331d44d33510f36eae5a02dd46609946643f1df02e04c436e585aea5e069b71d47fc4c2a9699928b84c82999a49a86058030fb15ba886ae3685cde098143ec2d693301)
(br 132
(k 6 9 0x1e0b013d8339903c942e92b2800d9abb98b80589ba9022fceabfe9209db8932f705d9ab86d8504de41285544aeee0b3303)
(k 8 12 0x159903c14022fc2a015b6f365e4010336f53b2fd942f4fc51472de6cbc928792d03f11f7490e47e25b7e07ba174390925012be55052ccb775030b6324265e17b4b700554e11e7663c5dac60ba4a15494cc3f45b92ec8121d828bfe06263c95406676c0a9356caf3ca08b627ac7a38263ff15a3c0490934210b97bb7d6dbc390f8782f809bd6c2d8f87f3803130049f2d95b9c8332d4704c134f92a8ffc56de37c797e56a7a95ade00934e56f6c1d8b83e060180626ea029ff4172f723c0c1527aae908b62d8f82a5aae16eb40285472665a0a9d4756c96e2a423e5f61680919988055d015962a5a821121257031f97c96d)))))
(br 156
(br 97
(k 6 11 0x34ea0fc579f486b868262ad6d0132a2f0be0c752890275288fc80f1a86a4f86304d43fdb40ff519798df80709c261a1f61d44c790193145a47c28835e73795adfefe6145261bc66d31b5)
(br 109
(k 7 13 0x9fe7ecf012a60247e66b3305c30240a0cc254ca33206ccca6516304b9e3f452d2443341968a9cfb52f0ff52223833c31147ee32e4cb879fb0804998c5451987f8251fba81c35cc98dc727072e00a251783b54f5)
(k 8 13 0xd536085b5495d74ea4a2f1065ec0c43f4178782af43217a883837a4c4c65ec17928250fd1b0bd455c025845eae0bd4202a209c720bc4e1f42023b8bc4db54c0c3a80c942a8b8355c114245ed21a4fea6fa10fc943c48b68355418878bc0d4c2509c1a12f6ca0482e07250241c8b81c9774795089582330140b82e08956c03136f1b3c235c28868c2da1e3603db56c243313d44c791cb9d921f8208a277517250fb036ebad84866d9259321)))
part6)))
(br 94
(br 112
(k 7 13 0x1d435870a56c608e302010c17d299a80683de6687682663ab148137570f2b13a8ef960606ba322030e0e0a4f6152fab81897eb3d042ea08a53d4cd3c2694c24410313570d186283220eccc5b570d48212299525309e30ed1f357ce12089c5404b868c1d99827344517cd4910f04c87c321d160c870258c87453141051997)
(br 182
(br 96
(k 7 12 0xc50f81802a6c21bc3e0617a9988027b1d05e3b0f0ecf75a048f85e87311f7002ad0f8e80d8593c0c0e5331e314c025490f010309152dfe54879d829838097e6805064241f870307b37d878240c028bdc3caa0e772e4396e5e438886b13e0612922fcdbf)
(k 8 13 0x16d1c471f7bf1d2dc05d6c4dbc170323a06124741d1e5c3ef68d4390257f521f68d57c16c951ccd742a9a25d16cfc4945c4d19090191d0043ab61d45c7c3d4352d978d17d1fe54d1c4c3c0571f71d350332c0271bf04c3edfaa4941f0be24e62a2e1a800879acb8010b078250f4903c0999c0c37010b351f078733d5a00a7a81f935439881f7071d00313170c2ea9e3c90e160e3e1291c2787a8868f86b604c32062f10015f0b10efeab30307bf2b))
(br 62
(k 8 12 0x5f1305351ce262f4107ec3e3a8bcbee4f50dc1918de47290a43f2a64e196e11c080a02839d8f22e00332823840c8c240053d57f40299b1958011903bb4232d96e79c99904792c6521480e250956c3f49a921d8644114ba802121d91f18b606e7c0c13036063a0e8f2e00a32071d0120a6a27a80e3a561a85e577e0031713750062e349841d5c7c35dd70d7e1941587260ac52ae33192522bc3435b1ec0909818bc4c954a042f83c7206561d40ca403c14f206c1130723af)
(k 7 11 0x1587b792908f8d0e0558c9e0c85c23e343808d8151718cce3df1a1c0413dbe6640b998ed8cce0b2608c7c488ac64b7231d030553b2302b511d3303e261c80c38390e4f504ff3083c38fe18871f95))))
(br 58
(br 214
(br 112
(k 7 12 0x12212488fba08785208412832fc2011cf7056ba08fcd4e61a83c5214969783e0f9041f1f71fc184505871261f9993f65f84438da387e025f46c093d8fd14013a8841287050f0fc6f410242a1082f094da85a3f61)
(k 8 14 0x24d4560f75f839014d60c7c2906a2b611f074c35bb610a3b8ccc65d0e2bdd04a6200d6a8220c2841b7319711c72312b0f721462286fc3e4970aff8158d4fe4c42b2f0f84fd0fb3785635429fc8565f7e0a390823e026fc3e491b24bd0a7a1d0497e18527c05211497cfe82b0cc2b0bbf0dea1621413103b8f99f27f65c30bba1eda5f8626a5f8d48e4fd970632e40b846b06826e9041df3bd80b811d9a91c740bdaafcc2008e878e6e10e2b5398755c971cb84ce0c02efdc43a1e520e1b35bbb899c4610e858750b60805cc341a60cd4721d8dee0b610f2b3f))
(br 226
(br 182
(k 8 13 0x178216d590244f1307a91e04f7b6be8050de60afa592f34412afd84564fe5245f83fdf40ed58847d0b491f0229247b69f8da1845c024c84afd86f5d116533da0f77fd1641ee0cc2c1d3bed7d2b0f0ab0e5f8322f1d0747fb4610780d751d3f1745d1d8557fd2425049582a0acf82a923f13e4ac3a90c7425931d90e09feeaba3a2a361fa4b97e01a1fa195d1d0ba3a3fda0557524252b5121400959780584804ad854d1c5fc1885bf5a8a23a659a42f3df0557639aac3a9f2fa59499f6f)
(br 112
(k 7 13 0x489f20fb5f6d00a4887daf8da5a5e35d047e00705192db52447ec32e3080fb1fa2813c62c8b33e5f6b062d41c9e22805b503edb57d04b51f870316d5aa08316d0450278e0e7d0f6a6ade3445f09410358267c1504bc02f11099cfc29263eda01d646a2286d9f05412f07e1ed4c21e0a504072d3ac3f0a87e4a4cb65d6361fa208fca6d43f6147)
(k 8 13 0x378d60c831f03c07d8160cd4078e9582f83bf0029ac1b08fd7e684b9aee897159992e9e0bcd48e0212e836e47250f716a3e4f8163e32e7f743444d09779fbf85304021a856b20257cfea0b10a086a668b27f2571e20a5e218246a04958728342c142b135049774c43db401f62f06926c93e041c43f4cc9f32075cc133b0beaf0fd1dbb83b1d710746d312983a81804491d131bdcad142cd42fbad2ec28e1d81a16bf02c6c888660e7b3b1d08a5f3b610f3f)))
(br 250
(k 8 13 0xfc78b585309f8790e2b2703a390763a1e7e0a23e3f02aecd41d00b1f61064a23b1d4927cbc3c4f01c9e38a8464040c40a26058a9a86c380483c5a8735610120c9d9a8e80e4f2f2b27a304e296f0ac52368fc2b404776c2b0ad44a64ebfebb394fb23c775119e1f208435de4c5be081e9a66369251e2b015af3537c3da807498490af8c1c1aa26280547d9beebfc6c0324cec7dc01ad19271f8e9de2d43a3c0f3f6197)
(br 218
(k 7 11 0x7e6a0fcb404b798df84e5e35c9cdec204212620ac096d31bf0bf1cb6958560ac9efcd4bc13df8163e068acfd843c351847c054d49efc1a83eca2de645398706f0bf5cac6d13c39c91d3ec5986a0f7214621eda3fbf07d1e23837b9d87ab9fb080e0d0d4643ee09c66b40f3f1d97)
(k 7 13 0x2bd0e2bc765c2f4395e3a8e38456624725c8ac22f57870b383e237e0fd840882894765d243c0546c170e970b4bce65fe04c6b8a87e9445629473791e17b68788e1a979841a98b688e7e02baedf350c24e8f47871bca418df82b1cb680915b6df978b21f56a3c2b3f610f7f310e29474fb7f9063330dd641eede2f3091e471cc38e62f290748e15b7a7d83f350fefcc21d97db)))))
part7)))
(br 210
(br 82
(br 184
(br 126
(k 6 8 0x4886508fc24230202c244c0b508350b1ec2a86f222da440a284e840b373f670f6862e8430b373d84869451e5025d291725)
(br 76
(k 7 11 0x19a48f209939a8094597d8664fc89a39f817490ba810fb819a8132904d1cfe5c4084c0c1320928ae05898381200e4a4f3031cc5c4cfc1b01da4653982c4c347c0dafd91406b78d68d2036044517054d5745205c4c13814179052a1751d5ec323d8843433204fc8619928b848a2288682fbbb0980d694319ab2d)
(br 66
(k 7 11 0x1fab38030d102ae0d836902409671282a0900c35a41fb059d761e0c8ae1a0681b6275071f8963cc01d52018caba28426e10e0e18d849208dc94251fb380496b340496a081dd9984f50f9d556651704e2a60838948422126911f279b68ea32039663fd0c505b43fd208caf8ca0fd0d8caa6208ae3e521a428c57a1e5147585573f0313)
(br 56
(k 8 15 0x1a1d9b81ad2094dd041e0ea06171300e04a4070684c849f87b837254f701b6e86bc8d206c09e8298949eedb152043774e40d1b8095706b49f9fa81f95d0361ee174fd57eca14513412843e8183f095fb012ea04bda28980e3d8b9294968170944ca08fce0ae8030c8061a1227a81aba29171305c090bb181e078485c359c09d7857033f00c3f7d8fb1bc49557036a04e2a1745c0e763601d5c170486b4814ba8160e0601c2aae751705c0b090d131f)
(k 7 11 0x135a8263e06aec0c848751745012eb8a048f22e0485cfcc7c213a8ff8411f15c572139812ca5a1d40c75afb1ee3ecff0c4c409e45e2b9d40d7b0348424b5bc4064da06120368184968fdbc60433250923e1d47fcfce6509e53d43f1dc25091d43e55ac61d40c790d1b43212bf6025d40933452d132fb29)))))
part8)
(br 74
(br 94
(k 8 11 0x2f90d2063e0b80b05033d4583a1f08c122e87c58070be2e3f0e0c2530b131c606be467b760dcfc204fc2418874fc4d045d07c7a3f130f01ee2603a0ebb1619d02be00e84034f7133f0135d81af9e91db80ef191826110b88c7c1881c9f3e0e95856088160217871f0449a4f838048e2c00838c400b342f0e3e0141c53010167383204c40517ff181919e809050acd92381004dea3b82dd44c7f098263b99888385b8eba84a13330d975130ea4a0212e2128ac150f22a0a6622436dea628083a737513173f29)
(br 214
(k 8 14 0x6e05ad1f80f6d32c2633e6b43cf6ecbb0db764200d143f6709007026d1b47e12260f63412d2119ecda3d37b710479051cc04a3f4ece7d205efe562cb1c404bdc9310a976d09158891d23033f0de24231438918d00c8cbc34bff8d2dae67a520267a007a1213d0fbb0241d131b83c1f874240900c6c4c8edc038285b331e67c540b1e4140527e45cd0420cf8bfce55e2282d8a9988a0b73017b2753885c0e3b3f2075d403cb13c066404a02ea126c8ea2636bf99c29f806012d815210da0e1533ad0540191046d27903733d295f1)
(k 8 12 0x23078a10f8b2346e304ec3c02c3a35a48d02e1c5e735f3d042a08a8265c0ff23024d223455762c1b848093107e94c8e267e3984c3721469edb93e06594765a2cc54169f02e1e142d0b5cebc10ac58c8a1187f8650d82a1e1463055148d4380519095fb27dafda46807018749ad0240787c38b0051a0764ce2128b848810339919f8133788c4846d87002465e0d217020b9089fc387733d29)))
(br 94
(k 6 11 0x752f90128e4e0a41e7fc742927d524f850575a15835e32719006522840c09270037ee0240e3f73e04f194ba9f8ecb804812f67e52048f6522b1c87b191d275b)
(k 8 14 0xf4bca53dcb710adf24e7fa37cf50a820b7022d849483b6e1db8d0a0ead97d97c8295ba2c753c447878f4614283f231db701f878428b5ab6105b614038048c5b2b67fcfc74a47ec2f0f41f7623e14231d2051e18cb43a7e5e6049cc1083552db0b8652368118b60474fc118e9b47a5f61b61507876e084a4297304e479f23ed4292d85102890d0a56e4611846a24e289f8e81f4457f698b378df4916dd9385d12c589c7f6e658763a0b72308ad2b72d1dad8b4783a2d3f292f3e711e1e3d07a5f76e23cb50a1fe25663a1cd5a0c81c3b7b1d3f2f3291fba3))))
(br 218
(br 98
(br 180
(k 7 12 0x83042da23969588d84838f3989f3f500b0d10b687c280d6120c285f4ee5c5b2a7312e23ad42b68455503c141d828f2df19555144c0d8158654e67a2a93e850f076121fe3cbc78fd89741092c75680f0b2e5b0fbd)
(br 174
(k 7 11 0x1f87eba8a0d17e7a43061f8e84215401bfaf9e9780337d68e91842169ac745e560d87f011fd02068a1243a4e1f9b4d413fc9a8a6a628749d5d742704e3613a8af8da8b04e9aa23d82e5868451e89c93075478e5c270d2780296cbb690916272b95)
(br 182
(br 94
(k 4 5 0x25cb62d9163d97e70fc135b0f)
(br 58
(k 8 13 0x1d9fdafc7e5b16145acd41ec14b4de3c816d26a04b7c726f1a4d57d4743c99c4d27c82ace1369353f50143f91d0ec4930c79f8de66b350f1c63a2f0a25a2f710ce12420e4249701cb474c22f3b2b07a925f8fc6a0d92e0a725a02605013d2f0b49239378673b359a8723537afa8e83a2f1fc26285ec15243c4bb7f81d82bda483b0561001a112b8968425081e39057b0393cbcae3c4369f85e56154090e8057d8d3fb1586b5d1fc27762cb43fef95fae0884fbdc681df43c00b2e2c1e9931c7f8b07e8b48d78b07aea481a13184da2d178285a2f553de7)
(k 7 12 0x565a850746723159d82d1d0265e461795cc8232d0725a3a0e8bf741ded0903c3d2143d5c557b03c57160f63a5606878283a0e8688d45ac05b071e01a133e2b08476475ac2004ac029e919780f9f8501a46068acb47456916c7731cd6c0f85490578e5e178fc3b03d05832f0ac748e8c2b118744985bf5f1e7)))
(k 5 8 0x53d2f0e805710e8013d369786d2f002e25a5e72ac739))))
(br 180
(k 7 11 0x1e85ada560f03ecde3f00a413591d3eda1f0a078a30f36c28fd8049598892c21f8acb413c68ad3ec19968fc09bde1f0a1998b6cb81e1be020b8d079f8260507806567a3f72a20d04315180903e68fe5c3c0fba87e270913475036b23bd)
(br 174
(k 7 12 0x5f350bcacda24862db2e01ee5b0302b6815a2b6b784d5799692d687215b42d0c5b42d1d1acda572a08c565a490ccfb0ebe208d7dbc9c4505e4e0a872541f2113fa90ed21b20a4287d7cb05f17f40978da83955f3de7)
(br 182
(br 94
(k 8 13 0x24c492099be0c2f1d07a352e82e26092f0f60a02aea487841bab58fa491c848011ed1a0d9a5e46009546b9550c3ec170393ee9911305c0e2ac89ac171a41d0cc49f0d8d6631639542ae3100c0e08a18d87e8011b0f79407d701c2eaa5d01c2303a1451dd6205c7c6c0d8fb083e3a548bad700795420e62be2518076131d464583b105c171f1f41f61317c3d430fd05c0307a3831bc3045aab1c1b48944bc3577071103cba00b38364513031f787)
(br 58
(br 226
(k 7 11 0x6e9bad727c9acd204411af5094231a0afa27caea48d26d1f867d9a5fd7d4acd91b4d26bd1dd0877d696b8fa5d6b498b3b43fd96f17c9a7107153d113087992cc4d7c2d15551b4330191a225e2d053d)
(k 8 14 0xbc923f0da6a428422242a0d9d243c0f907c2c47fac47c098182c3449015f1009869a818fb9de2d6d8702cdf710265771108da16ce0142c42be02836a98157cd4258b032b05e091f5acac33aff82b69518706b7124c68457d0c72e1c873595c59bd3ec288e8b43b9a89e430e3f134851890b6cb86a49188b4029e9787e025852435014f4bc3c14c26d78a00dde5f660d4fa1e125618832090350c6c1310cc51601a285877431bc2b622e954551787d0c26362198e68c2025842cee1c97af887d154f6bc7de1c6bc59bc6f2fa8e8498b2bcf61c6f53e80a3fdd72b4fb0a23a2d1dc4f218703ae24f3f978f1))
(k 8 14 0x1f4fe43c6b01cd6691ae0afa5d4901da268898beaa629afa20091829e9785d02e0afa9200afa93166f1d00f92d6b3683c05acda43d558742916134093f9158fb9a82a868d87d04c340c7de1c741e8787a1546e3fc3a1e98c381f21881c9e06560e8461e00cc61c2781958fb8072b95b6978aa2b1780a868862c1f0a27d0e0ac850e233108cb4bc24c583e141ad5e3f9490f1ac6b4943c58e8fb8075f0995400918283f96e9887a1405868ac01868d934757c41d3fe7a3)))
(k 6 13 0x6919ad27a28cb5b43a3f61c4b46d2f0772108efa16be69378ff53ed2e1f9798338d94436b380c16845302c15ac7ee540fd807bd97cdc7)))))
(br 98
part9
(br 174
(br 22
(k 7 12 0x290a40b5e1e5e850521b95858b4028c456290f2f014bee0043ca615b427ad8025619cfe0135f691827b58211d17251be6b1d00e0a5e22928702b6b055571d172d2146b0945c75243896c3c58003be171d294943b7938523448401018848c1699837053f95efdc46520581bd303872f3d)
(k 8 11 0x850442e0bc58e81d170a4f4b40715805213d2f20c148798485834906a2b98217213d831597e68662497de1460909780f1043dc3790c5c280cf040c3dc4e5b2e1680a7f188b4f4de10879483f31b858bc5a56da05c9a08544447451850ac4d232f124470e16aac34e1c46fe1082979e83a069682b11834b5ac168ec3c58c25596842169481e565e07d821278b3783e182bee9b3e1e29856da3))
(br 182
part10
(br 198
(br 132
(k 6 11 0x1061304b356b0a00d5ca200ca2ae0985a316c2f90f05c7b096505bf8801238e96c5bcd1463f6626692616f4a4170493dc8e04c3dda4eb11d8d7409a4aa47beb29b7)
(k 8 14 0x11b6277ad97835c6dd8061701fa4a61405017ac7a12abc7b6e16fa42f830b7ca24c1b79a24e93a432b75e20f74f4a6f403dd6358f7d697144747e416cb82d6b8ddd01043d60d2171a3f20a2d83c6b24c69edd8d203d74d20fb0304c9eebb3d1142d1e898260e23c692db87493c45d6c014029f26b498301e0b010160225af5890018307a485a07a78ba40f195b6f30015b47002b692002b7325a1a03ef0a1d194060780ada482b072f094551ec959417dad8196ee80f0302cb60f050160a05c08536501bf80d788e0b97843451547fe83992d3d297f1))
(k 8 13 0x17a4680f05879503c0f0b00b08c397a54046081554d20ebe27a3480c42c6928692f2050c4a11af89e8030c5567a1ee0f554d21eda1142404b889895468747f51e87b89b49fdb8d937c18deb62d892ed04c4b32af7eb08f643c69006b7b35e8b2142f02614851f2485eb61eda1a5b207d97d40fb49eb833948eb609e99031c4dea26110cc7f097beb22c1d41a7e91e6419fcbfc90a0b8ef6ec879f97a10dd4fc02854bd6c3b47f20a5e0157a6204d3207052faf90f3d29))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x50004100100000040000000000000000000000, 0x1000000044000000000000000000000000000) :=
  (br 102
(br 100
(br 68
(k 7 11 0x1fbd0fa89e22abe9729b138884b1316427bf10ff8284e86f20899c410137a51732aef2e4ffc4109c445ca09b9694a458a7b4823e52ae4f53ec3a6543ea7a594d803c70160bde4e3dd046b36019de963ff0f8d5640189964f695fcc13c4d66c103169e2b20bc47d4a4fdc12968f7a402ac87b8aaed013371f52788115509f61ee27df6813ba6f2a7a0ff27e7)
(br 60
(k 7 12 0x172ce320023fea67fb026025f7728da5884591386a2fb0843fee5fc0314db60ff2702442360a43fc0f75c879170193979898790a43212774b072125553018918631d25460fa2ab96ec59466a3ee4e5e62e4d4b93fb0ff04f2aa5db11)
(k 8 12 0xffc0792a8fcb7cdde831998de02b34b3e0b91acdde8108026eb25ef4b87de1494a9b350ff2e4110a79c27b9bd0274b1084ec6b9371f5043862704dfcc1b10836218354c0453304858cdc3d3b46a4e234b9a5c93606e6e95fccb952d1863d29c98e6f02d46e7371f50f7096632e445041f32ef6cf7a4459621fe179972a56f9fed27c7fe923d06a360fe111bef6f03e4361ff461b66687fb787fb444b7a480a6f3de72795)))
(br 94
(br 80
(k 6 10 0x891f98b8374b1b0624e2f8c4df7202189a41f0fa8624e0adbee4041f985b143fe26cc4244c0c1a94cdee70f9ce624e00cd66c17cb79d22731b911)
(br 68
(k 7 12 0xf1f52901fda0c98d2210d546c4af2999e8c525624550fa5794f4fec9c0193ed04553d0d26a0242a04e8a844c218246c66aa7a2c44cba5501b1fcd3a657941f893fb275f310c14f2886c60f92f9082162be9078670b148fe7a088e9950ff283f127f64f720df7212ccc366b3e0e5010b41e92ac6ff1fc9a86a95dd0f0d4353fb279b)
(k 7 12 0xb91e8df483c038072193b0c446fbc62bb82200d587cb7c8223d07b860fbb017ab1b1bdcab1b4fb2ac7e49c2ac6dbf4558df28a79c27e88dce68c75c81f362e07b1d360e19ecc020795f3271484f7213cdc4e28187ee0d2b98b144d4bcc03db2711971a4023d0fa8821e0bcf0c1e29b90ff4ab0f9b1ff)))
(br 58
(br 97
(k 7 10 0xc4f07b11d4367e60d8a30f28f0c3e400b143e5be6241f56382376e90021f2ab038443c111b8224a07037349ddc163ca893ffe713cc1f9b151625be404804e40f908d0e68798ea1126f04750798087e6b1d1002a2c144a58c31b06df413d2a6c5f2f21206c34cb0f984e7f301193731)
(k 8 11 0x7128011f490271788dab848320086c9e1a6e395124f17c502f8a1bdc1c6f70d03e4250aaf8b8d85fd17d145d3ecc598011b37070be0f31708a7bb8bee012271448f48c64e348a64db4f48a64f8b6674804b314f141101277718e77070798c4cc0c449443cc1740e24cb0f98c8993c511b0644e4f10c6ecc0f9088c10f71fd821e0f34f07d43ee903e43c4c0f97798adf20243e47f110f327770efb60d87f8ee1e633cdf6aac7313321))
(br 34
(k 7 11 0x27acc7d71cb906c3e65c0385d1ea551f42e4e3606f720e1101034fa2a49c5c4c0324419e901c27170fb72832223608423320446d7f47f59c5b32d042035903d17bb2cd28d201806160e4043e41502a9fb4b1eeb27ee029140c838840500b8ace06c25668a2e1f20081b25170b270f3)
(br 22
(k 7 10 0x1624f3911620e211ff0421f61104644b92ca6ea46c17697a57205695640f0fc86a6f07d2cd98827dd2c7b87989b26c0359a50574ab91f5310fdc3cc2cbb2edac114deeee42d7483e6c2d5c8fa82c9fb87982208809621b8fc9520d2f9132da577)
(k 8 15 0x113316404314f27b833c3078e40f59037b8385f346c17312726c0f5902e624edf6138253116accfd87d80f9b2c8a8552b2cdcd2822c50ac046098a786ca843dc0f59ed1587d9a5723ea01ee3e7a390b397bbb902f8dac85f088d964f47c02e367a3e3fe608164ab92e44e2102c0cac7a62488499396734cf2f91b0ff8452846f6426b94d972dd01cac9c21590f902fd0522998ff78a165427e61ff17c8dd98225c898364e0384405dcb6941327b9c45b146e622d591048e3782f93f741312b2ec27e75c80f7bba53d1f5e9))))))
(br 92
(br 100
(k 8 12 0x1f94a81fbb97f003a53f9dc88c581f17f2944e1f11100b4adb37391643ea7f309c2b3a04c5c9605c9e56244a9388a48f855272c84e59794e9722c9fdbf81507b93b5e6584c136ffdd27111c4960b802963708cd9640bce93afe388ff61b4b37172e2028bd49c4301cd88ee9c8a5349c93a09c58be73bb8e5a229e40f737022be0280f6674a7699fd125c808969d4485e24b37d95939c1bf4ca8114f13f44e94394ed3cda094a811bb4c032e406233a66a9ce7d339d4b3ab23f8179d550233a0a088bd43eab53ff273d)
(br 97
(br 58
(k 8 14 0x9e21e008bd70c0d8fa83ea4edc8f98019d0479d4b37d22780ea21382afec6286ebffd65fa02fa69e1b868d808b8a786e070d1f106b578f8dc9963eb2d540a132702eed271424e0f90f8d78781f19b0020e4e8e920153c4f9d01f73a06e033b723e60983d8736823e528bd5a60081f7b33a2a8e71b130320cd7b94030de70bf5f3a0a4e7a02080cee1dc8f409d280747a79b01d3a470fa0e5cce9c8f88111906e020e448b87a964e1e6698d2d34b00c010d01b0ff1906a5c4834bfa92c193701072b)
(k 8 12 0x81190300519010700f9a2c8fff4877010680c0d01437da3e0e56417270f334c1b0b8ff80a7fbcde90021ad30fdc17270f8b11927a788e21701e18798c5b11dc1734171ff5f1ab0d601ac8086c4eac9d236131f5044116ca3674072f5c30264e57878031f14700cbfe1b8d8963e3da00936268240896f20f8c48dc01114300d126297c6c40049d3c5867e6ae3e17d89d00e4e8e13c5af887f83e21b8450c0f89f98ca789164689e743e22f5c30f31d05ea0a1f30358ba60680c3fc2580f141f2564e9dc3fad334c9cc3278b4d64f48f50888a43c500c9e1f2388064f0f905c4b4327e2e188a1f32c5440f8a585d0cb14f4f10f3a7))
(br 115
(k 8 14 0x5089d39509b80f90f31d4b01e77234c37b91b950278e9b15239270f31d111900f31f17286b5887ccbde9c408f9844752d0c74b341e7560a11911c51b83ecd20c84a2fca0bd9ca91208d887e64d87ce243ec44aff8e4555969a7019e99506f0c0f98980425171788f8515283633d2c58e49cb21e63aae7481b8f886e1f20269ba41fe0f911ab01b00a6e023e204f38fb1fd32e6c447940f99a4655607d8887cca807ac80a0f0993f78fe0ff2b06c0a488d20a7fb3f34480f969b10f3a74f)
(k 8 12 0x9e27a9c1c45174441f1154bf4390f98ba3e213d388a1bb81f2698dddc0f33b83e4442e29dca2e1b8361f20eae00acc4a8fa5c3fe608272caf92d98ba7829c8c1ddc2782d986d5807c4e43cc3fc3d950260e2046c45dc26c6c449b130b27ee1ce188e391f10f31d02653d99186822088e8220ab487c6cd0c6b22944a7b1255ca3604cbdca517ae18220d89822d90bdc1202134109c8247094261e923e06f14228385e38a432f7314874e090f31d0348117b35703))))
(br 72
part11
(br 62
(br 202
(br 100
(br 145
(k 6 11 0x8e200dd9e84b0105fd9fd96bf9e39760c88c147c4e45d8771b0995dc4a602096ee028603b90041919d2c3fda1d60a3f26a00c3dc036f002df06af2327)
(k 8 12 0x2dedb0146a0176cf7bc5fd12c6caf3e1f01fa2a07cc36862580aa8facb1bc4e840a3f209884bd41ed090c030506c8aac887727e61652c3d15197f317a9884b0b12c942f107ff67534b430725ca0cf877411f0ef765ded976de7a020589625c683e4e860aa8a960ca980b182e4654c04008021eeb21a93a5989b81266e962167029c8253d108f981f14301b67509acaa96037625897b21754c0b4b015922c5d1caedf46e0142c01556f0026e008280b763f22a8aadebbe72723))
(br 101
(k 7 13 0x6e6f300f942d3933598b3113f302f7833305e7801839982c3fc0099acc0103844fcc0f999836179e044fcc79b11f02c32c32a108064302cdc960e21812423388aba12ac81919780080ca61b071260221174b2064625889f980921046422f1f302459035300cc6231bdc446f3c4f9260647634e37b85e2461789b82c132c822135d030b2391725ab)
(br 107
(k 8 12 0x6799e01cfcc32931b0ac7c6cc088c93c42c03844cc1613e2b10107770ff12c2125988a61f98f86712c7c47d8c27108fccc4dc4f8ac5dcc10b20a2a420e1f49c5d2117887a2edf49d2c440880c314b0b0360a93259091d393e61b33c29f3a7c4e2ef3e0d802de7a2ec7c41f36380377b65887f8f85d07cd06e42702ee67c7a632a09d2c452a8c13321071dc421097b827108fcd2c32626e5798c14f34b03c4e4203232f)
(br 99
(k 8 12 0x2166f0020e56088df60e3041c6e110b0447a2bb38316822638021608bb8387f807613bc6c1be506c076177176c218cf858170b0dc1cb20fd80216561e812012b310220e2c818a6025bd20721f2a60b0041c9ee019ae808391dd8b22a1ff56002166e0042c1b03070031f3632e47a0222096fe61609ead240ddbc2c2104c3617767a1b84f565c87f41cad84271b84e06e8b2b274fb6fb06a4e2a0d6ce139b85dc98ca84201af80613cdfccc5e4030a8846c80a9d58a613982961602d2c0ff3887356a6026e14c59051507cc0b820148a5ea0dd3cc0a160301072f)
(k 7 9 0xe4118d014ce164541c82928b83fe6f31c8083826688092c130298c1b0140713b13179004c66e60854530d8c4376101ab0d16542390e46797c98585624c660b01270909c56591642e939669c5d28564bc040c53058162982e3e42c81816027e61fe0d812a62caac0325859f980ff0bb1a70d23)))))
(br 154
(br 182
(k 8 12 0x4375707c222143053017302d730580ab8159b808cb55690a66e0fcbcb38d1291cc55210fd0ae85fd0d2cb3558075f0b7940a97c6e0cbb3957042fe7943035437f73170052ebe872562e8e55c0c860e4de18dcc16d237bfa1a58035715439731142c0e861760c63a102d0c73911421e50b78285fe72a6024602a6ea617455141243c5414eb25b7a8758a81844134bb100f2c2e8dc7105d0a9845d70705fe462b39016464b5f0119005caa9c5472d994e46260619cb941bf82dcd2c08d540b375310c235500a530b3707010d)
(br 212
(k 7 10 0x6ac69029141c0d035740e0640e0742218434b790c41f0403284440e8a00806f20046445aee4a70c8e70fa80e568615af464c46d87fdb9536ef50c7c045e50c76905fc043eae6521da1ff3e55881ab0d09f61fed34334dcc7c5703f10111732d39)
(k 8 11 0x1e6c400d08d84235eb9e4141e41c5d010fd0075f2100832220a3ea1081c1a0a80e22860080d5f508387e802361e0692c4b25096461f42cdc0e027280b422202c040b1f727c0ffa7236f09fefe0707c5bca0d47086491f00e0fb819791879483e00cac6b50c080f3e8a843071105096563f672248225d233785a8e1c8fd948fe05686eeaa0b8446f52a83bc8e22108896110b0841e845d305e4570681e843e35822ba676f50bb32a17503b9af)))
part12))
(br 42
(br 192
(br 202
(k 8 13 0x2cdc1c9b956e4370880b836f0b7a4032741f2e22b90c559d3306e3fa1b9541bb1b0b7942b90347f4c42f9c1811552f998d18012a8fece85ca93a2b96833028666e8605a798d38f980f6c80fd279bc9828de3372a9c6f538580d610225a321b866c29f5606d06de65edb98080d889acbe0083f4df6c008880173006560dbd0eec07b80b3a1b98802c6095760312e66597c2b804b4254e8fc49de1f6300f4f71095cc00bc82a3616634e1297cc01bbab59)
(br 130
(k 8 13 0x2ac1e0020b005e5cf4d567ee03eac74e98c3567ee4e6b97c830f0be0a2ff1ae0a0284d79760a82879385fe044143d4e27f48f9ed8b2308b49c02c123882e8d7b064ede07cc05270044e7fa2ff2d0ff43ec2139bc048297faf60f6c7e4011c5fc3e60a8ae021a0fa7893218e2025a0049e3e617c148f10fcaa93c197f8508026e3e600ba35e8fc82939660c02414b2008f98c8161ac2de029545513c15f43e613dcb4bd1f29af9d0fe415af004d22ff2ec3d3dcab17f83c836f5f5b9)
(br 194
(k 8 13 0x7338bf8020092ff157338a1817150b550125fe02d7ebc144f13c2cac062de16020442d3c7cc1a5fcaa0507ed49c02cc53c7cc15009bd646d8311f92ff3bc015ffd7cf3b75e5209feffb66f59cfda710c5527034f7a1a589e9c2180c0327ef95006ae00a18016f904a36014b95008a1a589c3e7df4e00d5c8d00a1869298581f343efa71c402348bca9fe8f80dc04647cc49264163f24e258171555029fc17c04647cebc01c4844550f9af99123a888597fc181701ab8011f31961bd)
(k 8 13 0x590c3981f38330aac6216fe6bea006c20264e1f383a30163f93c18270b611f96f15c33577a2c818895e565ccbb003116d9563e55b08aa621637b9bf9ca87317f96976ab1f188aabb0c47cc7e4ab0aa3e61cd2c9e095e42d64c418862d24e3f996f23155ac8fc9fb86fbb1e4fe5f0c5bd673f69c1292d5c3203c2c4a37d08981637a1aa822710be164317bb0a12a84b1f983616f1f3bd5f3))))
part13)
(br 182
part14
(br 174
(k 7 12 0x1bc1e9ee118fc8667105f481fc85a31dda5e91fb94a1f5601f203d300cc79d4a3e9a6312934d7cd4a7ee27b2c0101af87b9dedb5c8028ab041c037fe75287979de08d3c444f29122a918dc7b96823e91ff0710b9280f9c81128fa84b4a62e608c7e4229284f4ba2af807013f9572cbb095f47d57cc478809540313cbd5fcdf3a0fa8a6b004fb3a4a05e326150f7050dc1601bba5a7)
(br 164
(k 7 12 0x7d43087d4df9c279bd282e388889611a10b13c398da9834950b14cd1690afca0b6b04411ab86dce857cc1fb738e661e94680348d546cae1f722b8230476e846c2985836d854c2d321ee7503293534537a5010335f5c8fa837330dcee009dc7c772f9610ffd286e2119982028082e3e172a73a9405e9a941ff1ff9be57cc3dcd3296acdf269f7879783fe0a6be63ec37a6084f7f112f507)
(k 8 13 0x4983406be6690032303af9c08142aa941c130317a4f197698a55e97c8025595612557a620abcfa603988e74fb08c62c39cdc06763df76e40b4e9a627b8ff674b45e0160e21e95e8bc3f30660e1b4e467207fc55278369c1e463f103c7d4698c4bc2ab79b5d7a029fdcc91168dea9f5311f53f71bd43f632e4c160a0103f485e1fe547f2fdb25c8c2f310fe70aad7e70bd130b04607e7dde903f6810398c6dc9260713d2a2d0e7a695e90447f63fd1fc87e69cbd40629e578f7e715e230fe4c4691080c1c7ee9d1b32037cee93136c5feaf0116905024d215551fba70b9d29)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 5) 279 (0x50004500100000000000000000000000000000, 0x1000000044000040000000000000000000000) :=
  (br 96
(br 72
(br 105
(k 7 13 0x770c9fdd2e219084e409487885534bb8cc1e2026f70ee6e0ffdfd9163db50f3ae550f1590a4ff60cc3e25e3fe104a42fc97b93b569c29ccc0442be03e4676a0f159cf02577002ee1f613a7dd03a6095aa817769053fd8830f51668ed4696987c46a8a414b2ee331ff9103fea70f10b23fea70380858217f14eb2270f115)
(k 8 12 0x629e88866020e0770f9628083ac8330710e782c4f107f8058097ed19aa59830f88ff800839483d5554885640cc041f3d236a6089e3aa29325642709e8c0320f04bf65c0f5660d5a2cd1da827052f13b00408948f8861071d84e423b80c76215900e4e13ac8a80e1087c9dd67232e32cdeb200564a403808ccbc164520e0217e87886e8c3d6a8de3d5906cd21eb06044a47c47fc002b2308bf74e8c290a4152259adc9052a0806213d590f583b519))
part15)
part16)

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 5) 279 (0x450004100100000000000000000000000000000, 0x1000400044000040000000000000000000000) :=
  (br 86
(br 112
(k 7 11 0xa0b5302635ba8ead12e84e45c400a5fa7528879b8948892638ba8ec078984dc304364f37137750c230d1c49729d149ccc26f2616961d61605710dc0a0a4154c040086f821600afa5982429e22489bb1721f5374f011a6c644b4d82374f06d12164e9fc5f96344d0a585f93b030d)
(br 92
(k 8 16 0x1838b799ba5a7986c3f50ae647e21e2398ac1e63996e180d1f022325b2a01a02676b508be0a829f888147458fa803671f40608df444169403ea1e2d7023700c3ea3e844074a0a3fe005712f8ad3c1a3e0c844b6553ec0afad0f1237d078fc45f07ee89e0325958374b0f81a192d95096563f10061e7bb873a0153c150f10333a3f5388881bd09da5cb9c8e21543c4441b859c41a9e11cdd2c1c88867a51fc8a138b3b4461e974201cc088b584c640fa552e47130d03b92744b8b3743cc3e8292c063741496030f23d5)
(br 202
(br 188
(k 8 13 0xfa7f602d60464382068184f0f332c1ee4603420320d89005946683cc0c4222a591d0b38119f1264f253189e223e1fd9273a5a18c22320d6fa5f114f0f31f45fe3582101e7d0d79bca717c9682221ad02d562f91d69f7479a08464214f0f323050441508828e20a86c159302a1e2461ac3c475710f34f250945c9f42d3c0fa0a9d0f34f7106824c3cd3c2ccd229bcdcd2c11859560bc30ca0b2376f1825097b48ca101f69f6fa1ee2ffcd530137)
(k 7 11 0x340e844c03008289611054a9b589653455503ec3411a80f3413f50340f30b473701046190359e840c8a835740ee44b01e2a110fa0f1593050829fa6699a7e27f606e1aa64b2d0169e1e60641e2530b0687d4668587918082a0c88822f211845ac190ec9e60b0da103bb))
(br 212
(br 72
(k 6 10 0x10a8e20100211718528842930099829463c80ae202808390f18503c69c442d3cd10a86b8139102725fe8659cc0d695a1fd1d0ba1354ad5fd02d3cad970510272050119)
(k 8 12 0x5c9729ee27b80bd30643fce7b401058161f517d817a6520580085a7889ffb47c0a5aa1ff0e8e40c3901192d13c4f0046644010d08d930ca774c2cac1087d3b50aa43430d181fd131675b225a27c8340ad6dc80ad6dc94cb8c8183212dccca4a0b82c98ca39836e4520c81911a905e78a7f55318c3296720232a7ca3046e41fd399c83fa53a632885a9111f0bcd12c220867452c13542c1402f8a351f0b1949e0b1fa94873171cc171b05a79c928810b22820c0859021ad61e42c0a3282c1a4ba10ada4e406aa81a0b3f52901c3))
(k 7 13 0x8b541f7052e842c1aea9285d40846b93c8983923150d01437abc8a81cc091952812d1119031822882e852c2fa75aa6087d0f137392504410444e754119d050145ce98054ff358888c512f2769c2c053c059bd5e4150bd5a174237a9d4140192cbc6613c0a5fad0b011903ea930507d4290b010220a033b00c1f5050140401028ff80202ea8011d29c3191f90f3)))))
(br 94
(br 96
(k 8 11 0x13a0a4be53dc2fb0ee5c7c030380e1e07e8071105158fa8010453fcbfc017242c0125958fa801056f0043ca407e8cc761c903ab4e065c8a405391115a0ceb58cb96103190f2a1b92046e723f94a5d7e68020054c7f4ea01d9896c6033679a62668e69c1ccf91ee5f11978c7cc2310acb30719d2c1b0c92ebc010a97f5c318c844024ba101e23fa0fd0dccea61f8829ce6bf98328917d0f111070c6322443c4395365010541905039727)
(br 48
(br 123
(k 5 8 0xe7b6d50810b01b91cce443ad10ce61aa39a70765cd2cd124324dcc288ea16a9256527)
(k 8 13 0x3894c040db8a3c01015c58c1c815c5d4440e45527633b0fa4f1e47866b1ab43c13013b30535d506713630b3b07f4c609bc88b3449cd754130b1c6c3270d129db18e6d3b28183558cd2761e21da8805d51dc7da72840ac79a1754e688158df5524e31afcb2822e892a0aba02d4a18889b8f037290e62f34392f9ca39370be6ba24e03c72c6bf2ca19b4f9e2ab18450c041c0febea39e17e51ef205808760ec62a89b003366a631e02a366e0094e680b0127a90892571288517301750609d8391203cebae8897c527ea74e429c95cca24315934b))
(br 66
(k 8 15 0x6da2f340297e906d55ce7c78318b0f20e2fce82f9d2912f549d0a97ee63c2713a0adcc7a08db290c62a0527cd493ff02a18a0f3e3c0cc19c805d505e220df8d5c2f3b0b839cf04e2c649c74071d8c6176502731cf298ce687517b817bb5d06459bde1066cc63d160bdae83cd04acf070be0e19d7448e93cfa8d1355bcdaeef3560e3c8b23f548327cd20ce4ffcd40649ce41d8c8288218ab734273904e2e84c641c760a065720c948339b1e2ac609d969e7c298083206032060a0bf2ca024b39cf00e392709632bf3222b8061765cd2b)
(k 6 10 0x27ca45c9aa2b4185308d5023aa823ee3a1c924392bad8b04f785491769ee6a3547dc38c29ffa0c78392b5f9))))
(br 74
(br 92
(br 77
(k 7 10 0xf21e128742a1fa0640c010e89b010b26c543c514031309607074051c00a58025789f47d0f79f30f11c44bafb03a021e2de6726e07a6c01e29e199b0f1f42f9f5941c1903ee35c4e444371f5c43183e5941c0701c3e6c8b1f5010ec63190305)
(br 59
(k 7 12 0x3a2509ac56e5aa6599daa69359c8150300f04011e476734b01a19361d26d4ad10b26c543c514088066d021d8e896be04e2c1e1928a867210c1e6c543f4ab3488d0ed3ee94eb3881f244407010640c044649e2f839c80789c422839c5253c7ca707a9187cd84603cc462fecfb91447b4563ea1183b1903d505)
(k 7 12 0xc6b00f047f42a41fa320712194043a128a98a07988c7d41f2190b0f110c43013883ea2e48eba502f245432c7ecdc043c406022324f1f41ce41f03d48c3e6c230044511ed158fa84603d500c318c813d7d94e43ea0234d3c3201710fa223b034f31da3f164be8eb230f158539187cd8fa00958fa81e623d50f15f705)))
(br 100
(k 6 10 0x1c93e520c968334a001199154c5829a4464319485dae4fec3fe96a404b412a5833a584b190139a523cd)
(k 8 13 0x159c8039758904329c9a7725601ce6973405218013948802318b82a780208d88c8cda3005629e20285f74f66d191fe5f24f1ab03ef3fe4f14f880a032f7d30b10c760640c546597987d408cd9a828012906a0b560faf23f56aae50400cd9360a6a62163f2018ec0c819fd8070145d3eac0580e6c9b3531a50f303fa190f09622c0896cebe61fb12c0a17c09f89cae4632580c49d38f8b4a41b97c92259f880e1f76b91d649b2802a74e53b1982318297cd77629fb59c1287880f121d398c143c87899c65011b01602a66e734a218771b4f0054f13e94e43fd460ce7696032f354523935414f68fa8fc83ea0280e6c0339a50f50f323)))
part17)))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 5) 279 (0x4000050004100100000000000000000000000000000, 0x401000400044000040000000000000000000000) :=
  (br 74
(br 92
(br 77
(br 167
(k 6 8 0xa50247ec1fb07988cbfc07d3f5a6ca1d854020e5391a092ed3104ffc08acc1cda00871ed114f1f03d44fa7230f)
(k 8 17 0x3544ff2cb5cd79f7afb3546aeccf99ab3eeffa3f1529aaa5c908e9c234102201ec84b3ee6b87e84affa2a1e0e82e161508c69a089e3e059187a28061d032062a1fa262c8acb902de504150f164566a8aaf2821287c7d8b3de2c8bfc05bca08b2670a8787d8b9410543d7fc578928740114a824ab2018b2d925150fd07d4ff6aec9643f604765ae590023f164a9764b21fbbf1074190bafb1653de7cc08bc8ce023e92afb98653e994e4682094543d143c44b01dff41fb04a03cf9878d2800abfd3f2128035f3e6721e2828a03f772a508c7e50415470fd37))
(br 167
(br 59
(k 6 11 0x882abee450f10553db34a2d6943f1478b7fbb72407ecfeda65a232ff006ca4bb0c0ec4c0c2a014fd6983801838b69c8d0452904ffc4b8fc7b4d3411f03d44fa7230f)
(br 41
(k 7 11 0x53878385f13ce45df4f20545609295f464ae8aca57d9f907ec7dc907ed933f21f7253dd14e41cafd9f40979410ffc6d0453c7ca7230f0f11c4ab170028200a84324108c32a120b798f24f70fd0f29c4f17008fa1fb1139074f3)
(k 8 12 0x545c0e1101c664f04404071993c11014f700ed24f04406fc50c0942a9fa4f707ca081508eb823921e0b811330083a79e582e03044020e1a40701390050411eab243d0c13d3dc3cab0049e0e114f30f282325a41101390225f3ce4847aa1e86bfade62ac0e9ee19302038a844e41d83a087d08a787878852e18474e3c9643f7927203a082aa16a85e5f045e7243d0c3eca514e461e08eac0107089c8208f94e461e558020e1139afb0fb9211a0882230f4f707ec112c87ef2401ce47d4f70f127805043902247aac90f4345)))
(k 8 13 0x2ac152c8383a3ee7a180627d59e41517c3a158f17d0043a128a802250e9646c928acfc878afb82220e18414f90f0e80e2a26118f2074113c023f15280601c95380601807254e8208c2c3ca70bfba52f6e48fa820a8787ec49aae908e9c3f63f137c5dddc90544b4a3ca94a72f46503f48fb97994fa62341074230b0a87878986d3118d34113c7c0b230f022f233808fa4a6194fa6234133c230b0a87878823a7054b21fbc914fa6234105e15c90f43b145)))
(br 102
(br 196
(k 7 14 0x31a5504c4591a8922f4c50774850196694ffc55d99660a0b022172a002be060b0aaccc37a325669401d575f7a08aae54d4046553f556922cef45f631411f18c52b187f80f1633a47fec20a81e2160bf4f3d23ff611fbd23)
(k 8 13 0x154f23f600c4c037a83726a97ad55f31737ade65a5daa3f67218815315f3f9803638537d29723942803cf058f9723942b18049a8fcb986a4707e49eedec22091c3650472e60fde9aea80095b78034127dbe140072db20cbca083ccf887e505fcdcc33428aa7973b5a5c3142256f53a84a5fa1f11c721c87fab4e722208d4720a0eb3f0a1a86a3e391047e439ddcf70b0232900bde613bd3e626a9ee02c4c2a4f9491d043511c0a158f10fec8e7fa0139ebe2e4bea61aa28a42ebc7c1f07cd41f232b447ba737a58ba4107742e14230d404c2de50776f7546f1be1408a7f922f277730826f250a81e4947e504df0aad59a5c9))
(k 7 11 0xa5be3ebc858130b239fb8473f72c756bc6f07ab241c87ab26bc8c0484a154702402ed3906ea613c41c140b0198a0ad441590f306f33fb390f243174110564414f99f5208c8dab98019d87a8032fc923a5)))
(br 66
part18
(br 78
(br 58
(br 117
(k 7 10 0xee4e599660acf21063d3272f29c4e25b0c1e62d3b5f903ebf203ee6a5e66f27bd0329d0100c58979912de1fa018bec0f101b7a28a81532cbcf143b0ce88293a2043cdbc79539dca152854bcf141dc659c4eaf80b052c3b8ce8c88c22c55c3312309985a1f5f90d8f)
(br 89
(k 7 12 0xbf2326d0195fb031b4857c0cc78ce2789e1fa1e2bf237a741e0b864dba20c9b4bf34a3e63fe94b9600b454a0663e8c3f53b62479b4a6443a06c320d8121f6254b8f1d86d06db2c632062a032e23b5f901236608543cce010183e6274b4a4151b0f18f0d)
(k 7 12 0x2297c3a0943c45467064768f0f10d076bf3a6219cc43a501b43151980f1730374a67231e0761e48c7a0afc843a5002671e258e21e6388fafca780d604163c057582a964e0dee6034a3213fc0f155078a8331483c6cb3030150f51210519c8f17b8789660722da220185e862cf8c33c300c9e172fa50cc0db9c8805cf03cf22584676446462866453c0d9986c7891116d63)))
(br 42
(br 94
(k 6 10 0x122be0f894543c9c444c63220ab4c21f07007af2bc7e4d41f2fb3243f29f6f2702f30458c642e318c60e173ff410c643071f15afc80fe48bccbec2f8f98220a9fa1a8152fd3bd5b233e2b6f6d)
(br 202
(k 8 13 0x3ac443ed884b91068f98f200826442b26ae2b882389a8134b0f34f3313a1ea850fb89d0fb87a812c231350440e4713d0467f283e4d47c3b038134b4f0f3a91148e13b524e868d63ee1ea0feb946662820241f24eafdcbde0ce51c43fa5ee626a388112fd4f30f3192b41882ac75a31c2998471f01907acff28bdc3e85411145ee09358f6d00a5f614e060e1e5044407aa9c3a820f1f30cd5aa71b4fd02b49470cd1ea70647506757e40a8d86090a0806a75c4d4826e622088a6e1f456758c13e9c25c8b89a81e2078b68e27919411173)
(k 6 11 0x9fabf2007894a0c7b78fc84117c314283cca5bc1e478fa33f70446112c3cc3e068564d5c6307c6b22277304f710f35f9a7)))
(br 34
(br 112
(k 7 13 0x548659eb20c8a8321a096321e61ac3f662bec88340cc89080d045e84acf0ad4a5884dcc419e442aae2eaa434c1174053cc10a8bcad8fb0b45ec201e78cc4854a18a9b215911c53c13cdaca9611141f9e0a3383e446147e9bd40fa515191105b524f2b8babd07c5a1fd5727be80c95d524ea7e879b783cbd2f69c5e6ac20065eaebd026050119cf07)
(k 8 12 0x1b2cd5222166a91b9fc9a80613de64c01be8946d04c49d2f0730f1034046c4b1d82a42860c464150d032310c0f150960e433b01c21232fad0fdc03a70010722e4a9ebc03032060f4a0fdc2fc90714a7eec953819187986a278014f004642bc661d30443eee60af352f31f03cde621d8678c27c4466b6f45095e3b202e49c8088540b9e25392ff0423bad5e842032f37f83e0673c2a0de356d78780f35eab4ece6036f2327))
(k 7 11 0x2310c0706a71fd406018378c0f3a70772fd02a679e8602afee4b073bad003235697e874be943102a391fb0fcc11e48461e5fa59e7d280eb41ce482ccbf48c543c050a835050ae488deb680307084214f037661f002679e0e0a278966e2c476060bdea4cf570f1071515c03abc98611887a8c22198d29980f507a90d8f))))
part19)))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, false), (154, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004100004000000000000000000000000000, 0x400000401000000040000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004100100000040000000000000000000000, 0x1000000044000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004500100000000000000000000000000000, 0x1000000044000040000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x450004100100000000000000000000000000000, 0x1000400044000040000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, false), (170, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x4000050004100100000000000000000000000000000, 0x401000400044000040000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2.result
