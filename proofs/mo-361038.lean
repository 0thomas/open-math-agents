import OMAStatements.S_mo_361038
import Mathlib.Data.Nat.Find

/-!
# A Čech function in ZF

Use disjoint finite cubes. In block j each subset of [0,j) labels a
coordinate taking j+1 values. A set P is signalled by X if X ∩ P has
positive upper density in these cubes allowing weights that depend
only on coordinates whose labels include P ∩ [0,j).

To obtain a preimage of Y, in each block use at most one value of the
coordinate labelled by Y ∩ [0,j). Any signal containing a point
outside Y sees this coordinate as free in all sufficiently late
blocks, hence sees density at most 1/(j+1). In the other direction
we can preserve the density witnessing P for Y by choosing one
value of this coordinate by averaging and refining P to Y ∩ P.

The explicit choice of the countably many witnesses uses the fact
that the test in a fixed block only reads a finite prefix of P.
Finally put back the part of Y that did not signal at all.
-/

namespace OMA.S_mo_361038

/-- Classical truth values. All selection below will be by minimization on ℕ. -/
class Truth where
  dec : ∀ p : Prop, Decidable p

scoped instance (priority := low) [Truth] (p : Prop) : Decidable p := Truth.dec p

section
variable [Truth]

def least (p : ℕ → Prop) : ℕ :=
  if h : ∃ n, p n then Nat.find h else 0

theorem least_ok (p : ℕ → Prop) (h : ∃ n, p n) : p (least p) := by
  unfold least
  rw [dif_pos h]
  exact Nat.find_spec h

end

/-- Explicit pairing. It will suffice to use its image. -/
def tag (a b : ℕ) := (a+b) * (a+b) + a

theorem tag_mono {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) : tag a b ≤ tag c d :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add ha hb) (Nat.add_le_add ha hb)) ha

theorem tag_lt {a b c d : ℕ} (h : a+b < c+d) : tag a b < tag c d := by
  have g := Nat.mul_le_mul h h
  change (a+b+1) * (a+b+1) ≤ (c+d)*(c+d) at g
  rw [Nat.mul_succ, Nat.succ_mul] at g
  unfold tag
  omega

theorem tag_eq {a b c d : ℕ} (h : tag a b = tag c d) : a = c ∧ b = d := by
  have l : ¬a+b < c+d := fun h' => Nat.ne_of_lt (tag_lt h') h
  have r : ¬c+d < a+b := fun h' => Nat.ne_of_lt (tag_lt h') h.symm
  have s : a + b = c + d := by omega
  unfold tag at h
  rw [s] at h
  have ha : a = c := Nat.add_left_cancel h
  exact ⟨ha, by omega⟩

theorem tag_ge (a b : ℕ) : b ≤ tag a b := by
  unfold tag
  cases b with
  | zero => exact Nat.zero_le _
  | succ b =>
    have h := Nat.mul_le_mul (show b+1 ≤ a+(b+1) by omega)
      (show 1 ≤ a+(b+1) by omega)
    rw [Nat.mul_one] at h
    omega

/-- Two subsets agree on the first n bits. -/
def Same (A B : Set ℕ) (n : ℕ) : Prop := ∀ i, i < n → (i ∈ A ↔ i ∈ B)

section
variable [Truth]

def word (A : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * word A n + if n ∈ A then 1 else 0

def stop : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * stop n

theorem word_lt (A : Set ℕ) (n : ℕ) : word A n < stop n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [word, stop]
    split <;> omega

theorem word_eq {A B : Set ℕ} {n : ℕ} (h : word A n = word B n) :
    Same A B n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [word, word] at h
    have hh : word A n = word B n ∧ (n ∈ A ↔ n ∈ B) := by
      rcases Decidable.em (n ∈ A) with ha|ha <;>
        rcases Decidable.em (n ∈ B) with hb|hb
      · rw [if_pos ha, if_pos hb] at h
        exact ⟨by omega, fun _ => hb, fun _ => ha⟩
      · rw [if_pos ha, if_neg hb] at h
        omega
      · rw [if_neg ha, if_pos hb] at h
        omega
      · rw [if_neg ha, if_neg hb] at h
        exact ⟨by omega, fun e => (ha e).elim, fun e => (hb e).elim⟩
    intro i hi
    have h' := ih hh.1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | l
    · rw [e]; exact hh.2
    · exact h' i l

end

/-- Direct finite summation so we can audit the proof without any choice axiom. -/
def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp f n + f n

theorem sum_le {f g : ℕ → ℕ} {b : ℕ} (h : ∀ i, i < b → f i ≤ g i) :
    addUp f b ≤ addUp g b := by
  induction b with
  | zero => exact Nat.le_refl 0
  | succ b ih =>
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h b (Nat.lt_succ_self b))

theorem sum_eq {f g : ℕ → ℕ} {b : ℕ} (h : ∀ i, i < b → f i = g i) :
    addUp f b = addUp g b :=
  Nat.le_antisymm (sum_le fun i hi => Nat.le_of_eq (h i hi))
    (sum_le fun i hi => Nat.le_of_eq (h i hi).symm)

theorem sum_const (k b : ℕ) : addUp (fun _ => k) b = b*k := by
  induction b with
  | zero => exact (Nat.zero_mul k).symm
  | succ b ih => rw [addUp, ih, Nat.succ_mul]

theorem sum_plus (f g : ℕ → ℕ) (b : ℕ) :
    addUp (fun i => f i + g i) b = addUp f b + addUp g b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [addUp, ih, addUp, addUp]; omega

theorem sum_mul (k : ℕ) (f : ℕ → ℕ) (b : ℕ) :
    addUp (fun i => k * f i) b = k * addUp f b := by
  induction b with
  | zero => exact (Nat.mul_zero k).symm
  | succ b ih => rw [addUp, ih, addUp, Nat.mul_add]

theorem sum_single (k a b : ℕ) :
    addUp (fun i => if i = a then k else 0) b = if a < b then k else 0 := by
  induction b with
  | zero => rw [if_neg (Nat.not_lt_zero a)]; rfl
  | succ b ih =>
    rw [addUp, ih]
    split <;> split <;> split <;> omega

/-- Averaging with zero weights allowed. -/
theorem avg {f g : ℕ → ℕ} {b k : ℕ} (hz : ∀ i, i < b → g i ≤ k*f i)
    (hp : 0 < addUp f b)
    (h : addUp f b ≤ addUp g b) : ∃ i, i < b ∧ 0 < f i ∧ f i ≤ g i := by
  induction b with
  | zero => exact (Nat.not_lt_zero _ hp).elim
  | succ b ih =>
    rw [addUp] at hp
    rw [addUp, addUp] at h
    by_cases h' : 0 < f b ∧ f b ≤ g b
    · exact ⟨b, Nat.lt_succ_self _, h'⟩
    have nh : f b ≤ g b → f b = 0 := by
      intro hle
      exact Nat.eq_zero_of_not_pos (fun hp' => h' ⟨hp', hle⟩)
    clear h'
    have t := sum_le (b := b) (g := fun i => k * f i) (fun i hi => hz i (Nat.lt_succ_of_lt hi))
    rw [sum_mul] at t
    have z : addUp f b ≠ 0 := by
      intro he
      rw [he, Nat.mul_zero] at t
      have hf : f b ≤ g b := by omega
      have := nh hf
      omega
    obtain ⟨i, hi, hpos, hle⟩ :=
      ih (fun i hi => hz i (Nat.lt_succ_of_lt hi))
        (Nat.pos_of_ne_zero z)
        (by
          by_cases he : f b = 0
          · have hb := hz b (Nat.lt_succ_self b)
            rw [he, Nat.mul_zero] at hb
            omega
          exact Nat.le_of_not_gt (fun hlt =>
            he (nh (by omega))))
    exact ⟨i, Nat.lt_succ_of_lt hi, hpos, hle⟩

end OMA.S_mo_361038

namespace OMA.S_mo_361038

abbrev Point := ℕ → ℕ

def put (x : Point) (i v : ℕ) : Point := fun a => if a = i then v else x a

/-- Sum f on the b-ary cube of dimension m, retaining the tail of x. -/
def vol (b : ℕ) (f : Point → ℕ) : ℕ → Point → ℕ
  | 0, x => f x
  | m+1, x => addUp (fun v => vol b f m (put x m v)) b

def InBox (b m : ℕ) (x y : Point) : Prop :=
  (∀ i, i < m → y i < b) ∧ ∀ i, m ≤ i → y i = x i

theorem vol_le {b m : ℕ} {x : Point} {f g : Point → ℕ}
    (h : ∀ y, InBox b m x y → f y ≤ g y) : vol b f m x ≤ vol b g m x := by
  induction m generalizing x with
  | zero =>
    exact h x ⟨fun i hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
  | succ m ih =>
    rw [vol, vol]
    apply sum_le
    intro v hv
    apply ih
    intro y hy
    apply h
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | l
      · subst i
        rw [hy.2 m (Nat.le_refl _), put, if_pos rfl]
        exact hv
      exact hy.1 i l
    · intro i hi
      rw [hy.2 i (by omega), put, if_neg (show i ≠ m by omega)]

theorem vol_eq {b m : ℕ} {x : Point} {f g : Point → ℕ}
    (h : ∀ y, InBox b m x y → f y = g y) : vol b f m x = vol b g m x :=
  Nat.le_antisymm (vol_le fun y hy => Nat.le_of_eq (h y hy))
    (vol_le fun y hy => Nat.le_of_eq (h y hy).symm)

theorem vol_zero (b m : ℕ) (x : Point) : vol b (fun _ => 0) m x = 0 := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [vol, sum_eq (g := fun _ => 0) (fun v _ => ih (put x m v)), sum_const, Nat.mul_zero]

theorem vol_pos {b m : ℕ} (hb : 0 < b) (x : Point) : 0 < vol b (fun _ => 1) m x := by
  induction m generalizing x with
  | zero => exact Nat.zero_lt_succ _
  | succ m ih =>
    rw [vol]
    have h := sum_le (f := fun _ => 1) (b := b)
      (g := fun v => vol b (fun _ => 1) m (put x m v)) (fun v _ => ih _)
    rw [sum_const, Nat.mul_one] at h
    exact Nat.lt_of_lt_of_le hb h

theorem vol_plus (b m : ℕ) (x : Point) (f g : Point → ℕ) :
    vol b (fun y => f y + g y) m x = vol b f m x + vol b g m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [vol, vol, vol, ← sum_plus]
    exact sum_eq fun i _ => ih (put x m i)

theorem vol_sum (b m r : ℕ) (x : Point) (f : ℕ → Point → ℕ) :
    vol b (fun y => addUp (fun i => f i y) r) m x = addUp (fun i => vol b (f i) m x) r := by
  induction r with
  | zero => exact vol_zero _ _ _
  | succ r ih =>
    simp only [addUp]
    rw [vol_plus, ih]

/-- Free means that no test is imposed on coordinate a. -/
def Free (a : ℕ) (f : Point → ℕ) : Prop :=
  ∀ x y : Point, (∀ i, i ≠ a → x i = y i) → f x = f y

def cut (a v : ℕ) (f : Point → ℕ) (x : Point) := if x a = v then f x else 0

theorem slices {a m b : ℕ} (ha : a < m) (x : Point) (f : Point → ℕ) :
    addUp (fun i => vol b (cut a i f) m x) b = vol b f m x := by
  rw [← vol_sum]
  apply vol_eq
  intro y hy
  have h := sum_eq (b := b) (f := fun i => cut a i f y)
    (g := fun i => if i = y a then f y else 0) (fun i _ => by
      unfold cut
      split <;> split <;> first | rfl | omega)
  rw [h, sum_single, if_pos (hy.1 a ha)]

theorem put_vol {a b : ℕ} {f : Point → ℕ} (hf : Free a f) (x : Point) (v : ℕ) :
    vol b f a (put x a v) = vol b f a x := by
  let g := fun y => f (put y a v)
  have gen : ∀ m, m ≤ a → ∀ z, vol b f m (put z a v) = vol b g m z := by
    intro m
    induction m with
    | zero => intro _ z; rfl
    | succ m ih =>
      intro hm z
      rw [vol, vol]
      apply sum_eq
      intro t _
      have comm : put (put z a v) m t = put (put z m t) a v := by
        funext i
        unfold put
        split <;> split <;> first | rfl | omega
      rw [comm, ih (by omega)]
  rw [gen a (Nat.le_refl _)]
  exact vol_eq fun y _ => hf _ _ (fun i hi => if_neg hi)

/-- A specified value of a free coordinate has at most 1/b of the mass. -/
theorem thin {a m b : ℕ} {f : Point → ℕ} (ha : a < m) (hf : Free a f)
    (x : Point) (v : ℕ) : b * vol b (cut a v f) m x ≤ vol b f m x := by
  induction m generalizing x with
  | zero => exact (Nat.not_lt_zero _ ha).elim
  | succ m ih =>
    rw [vol, vol]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with e | l
    · subst m
      have h1 : ∀ i, i < b → vol b (cut a v f) a (put x a i) =
          if i = v then vol b f a x else 0 := by
        intro i _
        rw [← put_vol hf x i]
        split
        next hi =>
          apply vol_eq
          intro y hy
          unfold cut
          rw [hy.2 a (Nat.le_refl _), put, if_pos rfl, if_pos hi]
        next hi =>
          rw [← vol_zero b a (put x a i)]
          apply vol_eq
          intro y hy
          unfold cut
          rw [hy.2 a (Nat.le_refl _), put, if_pos rfl, if_neg hi]
      rw [sum_eq h1, sum_eq (g := fun _ => vol b f a x)
        (fun i _ => put_vol hf x i), sum_single, sum_const]
      split
      · exact Nat.le_refl _
      · rw [Nat.mul_zero]; exact Nat.zero_le _
    rw [← sum_mul]
    exact sum_le fun i _ => ih l (put x m i)

end OMA.S_mo_361038

namespace OMA.S_mo_361038

def pack (x : Point) : ℕ → ℕ
  | 0 => 0
  | i+1 => tag (pack x i) (x i)

theorem pack_eq {x y : Point} {m : ℕ} (h : pack x m = pack y m) :
    ∀ a, a < m → x a = y a := by
  induction m with
  | zero => intro a ha; omega
  | succ m ih =>
    rw [pack, pack] at h
    intro a ha
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with e | l
    · subst a; exact (tag_eq h).2
    exact ih (tag_eq h).1 a l

theorem pack_bound (x : Point) (m b : ℕ) (h : ∀ i, i < m → x i < b) :
    pack x m ≤ pack (fun _ => b) m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [pack, pack]
    exact tag_mono (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (Nat.le_of_lt (h m (Nat.lt_succ_self m)))

/-- The j-th finite cube has one coordinate per subset of {0,...,j-1}. -/
def pt (j : ℕ) (x : Point) := tag j (pack x (stop j))

def Box (j : ℕ) := InBox (j+1) (stop j) (fun _ => 0)

def bound (j : ℕ) := pt j (fun _ => j+1) + j + 1

theorem pt_lt {j : ℕ} {x : Point} (hx : Box j x) : pt j x < bound j := by
  have h : pt j x ≤ pt j (fun _ => j+1) :=
    tag_mono (Nat.le_refl _) (pack_bound x _ _ hx.1)
  unfold bound
  omega

theorem pt_ge (j : ℕ) (x : Point) : j ≤ pt j x := by
  unfold pt tag
  omega

def mass (j : ℕ) (w : Point → ℕ) := vol (j+1) w (stop j) (fun _ => 0)

theorem mass_le {j : ℕ} {f g : Point → ℕ} (h : ∀ x, Box j x → f x ≤ g x) :
    mass j f ≤ mass j g := vol_le h

theorem mass_eq {j : ℕ} {f g : Point → ℕ} (h : ∀ x, Box j x → f x = g x) :
    mass j f = mass j g := vol_eq h

variable [Truth]


/-- A weight for P can only depend on coordinates whose labels contain
all the first j bits of P that are set. -/
def Respects (j : ℕ) (P : Set ℕ) (w : Point → ℕ) :=
  ∀ i, i < j → i ∈ P → ∀ A : Set ℕ, i ∉ A → Free (word A j) w

def mask (j : ℕ) (Z : Set ℕ) (w : Point → ℕ) (x : Point) :=
  if pt j x ∈ Z then w x else 0

def Loud (Y P : Set ℕ) (k j : ℕ) : Prop :=
  ∃ w, Respects j P w ∧ 0 < mass j w ∧
    mass j w ≤ k * mass j (mask j (Y ∩ P) w)

theorem mask_le (j : ℕ) (Z : Set ℕ) (w : Point → ℕ) (x : Point) :
    mask j Z w x ≤ w x := by
  unfold mask
  split
  · exact Nat.le_refl _
  exact Nat.zero_le _

theorem loud_mono {Y Z P S : Set ℕ} {k j : ℕ} (h : Loud Y P k j)
    (hs : ∀ i, i < j → i ∈ S → i ∈ P)
    (hy : ∀ x, Box j x → pt j x ∈ Y ∩ P → pt j x ∈ Z ∩ S) :
    Loud Z S k j := by
  obtain ⟨w, hw, hp, hk⟩ := h
  refine ⟨w, fun i hi hS => hw i hi (hs i hi hS), hp, Nat.le_trans hk
    (Nat.mul_le_mul_left _ (mass_le ?_))⟩
  intro x hx
  unfold mask
  split
  next he => rw [if_pos (hy x hx he)]
  exact Nat.zero_le _

theorem loud_local {Y P S : Set ℕ} {k j : ℕ} (h : Loud Y P k j)
    (hs : Same P S (bound j)) : Loud Y S k j :=
  loud_mono h (fun i hi he => (hs i (by unfold bound; omega)).mpr he)
    (fun _ hx he => ⟨he.1, (hs _ (pt_lt hx)).mp he.2⟩)

theorem loud_meets {Y P : Set ℕ} {k j : ℕ} (h : Loud Y P k j) :
    ∃ i, i ∈ Y ∩ P := by
  obtain ⟨w, _, hp, hk⟩ := h
  apply Decidable.byContradiction
  intro hn
  have h0 : mass j (mask j (Y ∩ P) w) = mass j (fun _ => 0) :=
    mass_eq fun x _ => if_neg (fun he => hn ⟨pt j x, he⟩)
  rw [h0, mass, mass, vol_zero, Nat.mul_zero] at hk
  exact Nat.not_lt_of_ge hk hp

theorem loud_split {Y Z P : Set ℕ} {k j : ℕ} (h : Loud (Y ∪ Z) P k j) :
    Loud Y P (k+k) j ∨ Loud Z P (k+k) j := by
  obtain ⟨w, hw, hp, hk⟩ := h
  have boundSum : mass j (mask j ((Y ∪ Z) ∩ P) w) ≤
      mass j (mask j (Y ∩ P) w) + mass j (mask j (Z ∩ P) w) := by
    unfold mass
    rw [← vol_plus]
    apply vol_le
    intro x _
    unfold mask
    split
    next hh =>
      rcases hh.1 with he | he
      · rw [if_pos (show pt j x ∈ Y ∩ P from ⟨he, hh.2⟩)]
        exact Nat.le_add_right _ _
      rw [if_pos (show pt j x ∈ Z ∩ P from ⟨he, hh.2⟩)]
      exact Nat.le_add_left _ _
    exact Nat.zero_le _
  have h' := Nat.le_trans hk (Nat.mul_le_mul_left k boundSum)
  rw [Nat.mul_add] at h'
  rcases Nat.le_total (k * mass j (mask j (Z ∩ P) w))
    (k * mass j (mask j (Y ∩ P) w)) with hle | hle
  · exact Or.inl ⟨w, hw, hp, by rw [Nat.add_mul]; omega⟩
  exact Or.inr ⟨w, hw, hp, by rw [Nat.add_mul]; omega⟩

theorem loud_tail (j : ℕ) (hj : 0 < j) :
    Loud {n | 0 < n} Set.univ 1 j := by
  let w : Point → ℕ := fun _ => 1
  refine ⟨w, fun _ _ _ _ _ _ _ _ => rfl, vol_pos (Nat.zero_lt_succ j) _, ?_⟩
  rw [Nat.one_mul]
  apply mass_le
  intro x _
  have he : pt j x ∈ {n | 0 < n} ∩ (Set.univ : Set ℕ) :=
    ⟨Nat.lt_of_lt_of_le hj (pt_ge j x), trivial⟩
  rw [mask, if_pos he]

end OMA.S_mo_361038

namespace OMA.S_mo_361038

variable [Truth]

def part (Y : Set ℕ) (j v : ℕ) : Set ℕ :=
  {i | i ∈ Y ∧ ∃ x, pt j x = i ∧ x (word Y j) = v}

/-- Cut the cube at the coordinate labelled by the target itself.
The weight after the cut is still valid for the smaller output P ∩ Y. -/
theorem narrow {Y P : Set ℕ} {k j : ℕ} (h : Loud Y P k j) :
    ∃ v, v < j+1 ∧ Loud (part Y j v) (Y ∩ P) k j := by
  obtain ⟨w, hw, hp, hk⟩ := h
  let a := word Y j
  let u := mask j (Y ∩ P) w
  let f := fun v => mass j (cut a v w)
  let g := fun v => mass j (cut a v u)
  have hf : addUp f (j+1) = mass j w := slices (word_lt Y j) _ w
  have hg : addUp g (j+1) = mass j u := slices (word_lt Y j) _ u
  have hg' : ∀ v, v < j+1 → k * g v ≤ k * f v := by
    intro v _
    apply Nat.mul_le_mul_left
    apply mass_le
    intro x _
    unfold cut
    split
    · exact mask_le _ _ _ _
    exact Nat.le_refl _
  rw [← hf] at hp hk
  change addUp f (j+1) ≤ k * mass j u at hk
  rw [← hg, ← sum_mul] at hk
  obtain ⟨v, hv, hvp, hvk⟩ := avg hg' hp hk
  refine ⟨v, hv, cut a v w, ?_, hvp, Nat.le_trans hvk (Nat.mul_le_mul_left _ (mass_le ?_))⟩
  · intro i hi hiy A hiA x y he
    have hne : a ≠ word A j := fun e => hiA ((word_eq e i hi).mp hiy.1)
    unfold cut
    rw [he a hne, hw i hi hiy.2 A hiA x y he]
  · intro x _
    unfold cut
    split
    next he =>
      unfold u mask
      split
      next hx =>
        have hx' : pt j x ∈ part Y j v ∩ (Y ∩ P) :=
          ⟨⟨hx.1, x, rfl, he⟩, hx⟩
        rw [if_pos hx']
        exact Nat.le_of_eq (if_pos he).symm
      exact Nat.zero_le _
    exact Nat.zero_le _

/-- If at most one value of the target coordinate is used, a point outside
the target cannot be signalled at a fixed density in sufficiently late blocks. -/
theorem exclude {Y Q P : Set ℕ} {n k j : ℕ} (hn : n ∉ Y) (hnp : n ∈ P)
    (hnj : n < j) (hkj : k < j+1) (v : ℕ) (hv : ∀ x, pt j x ∈ Q → x (word Y j) = v)
    (h : Loud Q P k j) : False := by
  obtain ⟨w, hw, hp, hk⟩ := h
  have hs : mass j (mask j (Q ∩ P) w) ≤ mass j (cut (word Y j) v w) := by
    apply mass_le
    intro x _
    unfold mask
    split
    next he => rw [cut, if_pos (hv x he.1)]
    exact Nat.zero_le _
  have ht : (j+1) * mass j (cut (word Y j) v w) ≤ mass j w :=
    thin (word_lt Y j) (hw n hnj hnp Y hn) _ v
  have hu := Nat.le_trans hk (Nat.mul_le_mul_left k hs)
  have hvp : 0 < mass j (cut (word Y j) v w) := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e, Nat.mul_zero] at hu
    exact Nat.not_lt_of_ge hu hp
  exact Nat.not_lt_of_ge (Nat.le_trans ht hu) (Nat.mul_lt_mul_of_pos_right hkj hvp)

end OMA.S_mo_361038

namespace OMA.S_mo_361038

/-! ## Simultaneous witnesses without countable choice

A canonical point of a nonempty Gδ subset of Cantor space. At each
stage take the shortest extendible prefix forcing the next requirement
and break ties by the least numerical word. Extendibility means existence
of a full witness and is just a predicate, with no witness selected. -/

abbrev Req := Set ℕ → ℕ → Prop
abbrev Seg := ℕ × Set ℕ

def Valid (V : Req) (P : Set ℕ) := ∀ t, V P t

def Possible (V : Req) (s : Seg) := ∃ P, Valid V P ∧ Same s.2 P s.1

def Candidate (V : Req) (s : Seg) (t m : ℕ) (P : Set ℕ) :=
  s.1 ≤ m ∧ Valid V P ∧ Same s.2 P s.1 ∧ ∀ Q, Same P Q m → V Q t

def OpenReq (V : Req) :=
  ∀ P t, V P t → ∃ m, ∀ Q, Same P Q m → V Q t

def Follows (s u : Seg) := s.1 ≤ u.1 ∧ Same s.2 u.2 s.1

theorem follows_trans {s u v : Seg} (h : Follows s u) (g : Follows u v) : Follows s v :=
  ⟨Nat.le_trans h.1 g.1, fun i hi => (h.2 i hi).trans (g.2 i (Nat.lt_of_lt_of_le hi h.1))⟩

variable [Truth]

def len (V : Req) (s : Seg) (t : ℕ) :=
  least (fun m => ∃ P, Candidate V s t m P)

def nextSeg (V : Req) (s : Seg) (t : ℕ) : Seg :=
  let m := len V s t
  let a := least (fun i => ∃ P, Candidate V s t m P ∧ word P m = i)
  (m, {i | i < m ∧ ∃ P, word P m = a ∧ i ∈ P})

theorem step_ok {V : Req} (ho : OpenReq V) {s : Seg} (hs : Possible V s) (t : ℕ) :
    Follows s (nextSeg V s t) ∧ Possible V (nextSeg V s t) ∧
    ∀ Q, Same (nextSeg V s t).2 Q (nextSeg V s t).1 → V Q t := by
  let m := len V s t
  have hex : ∃ P, Candidate V s t m P := by
    apply least_ok (fun r => ∃ P, Candidate V s t r P)
    obtain ⟨P, hp, he⟩ := hs
    obtain ⟨r, hr⟩ := ho P t (hp t)
    exact ⟨s.1+r, P, Nat.le_add_right _ _, hp, he,
      fun Q h => hr Q (fun i hi => h i (by omega))⟩
  let a := least (fun i => ∃ P, Candidate V s t m P ∧ word P m = i)
  have ha : ∃ P, Candidate V s t m P ∧ word P m = a := by
    apply least_ok (fun i => ∃ P, Candidate V s t m P ∧ word P m = i)
    obtain ⟨P, h⟩ := hex
    exact ⟨_, P, h, rfl⟩
  obtain ⟨P, ⟨hle, hp, he, ht⟩, hc⟩ := ha
  have hsame : Same (nextSeg V s t).2 P m := by
    intro i hi
    constructor
    · rintro ⟨_, Q, hq, hmem⟩
      exact (word_eq (hq.trans hc.symm) i hi).mp hmem
    exact fun h => ⟨hi, P, hc, h⟩
  exact ⟨⟨hle, fun i hi => (he i hi).trans (hsame i (Nat.lt_of_lt_of_le hi hle)).symm⟩,
    ⟨P, hp, hsame⟩, fun Q h => ht Q (fun i hi => (hsame i hi).symm.trans (h i hi))⟩

def levels (V : Req) : ℕ → Seg
  | 0 => (0, ∅)
  | t+1 => nextSeg V (levels V t) t

def pick (V : Req) : Set ℕ :=
  {i | ∃ t, i < (levels V t).1 ∧ i ∈ (levels V t).2}

theorem pick_ok {V : Req} (ho : OpenReq V) (he : ∃ P, Valid V P) : Valid V (pick V) := by
  have hp : ∀ t, Possible V (levels V t) := by
    intro t
    induction t with
    | zero =>
      obtain ⟨P, h⟩ := he
      exact ⟨P, h, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih => exact (step_ok ho ih t).2.1
  have chain : ∀ a b, a ≤ b → Follows (levels V a) (levels V b) := by
    intro a b hab
    induction hab with
    | refl => exact ⟨Nat.le_refl _, fun _ _ => Iff.rfl⟩
    | step h ih => exact follows_trans ih (step_ok ho (hp _) _).1
  intro t
  apply (step_ok ho (hp t) t).2.2
  intro i hi
  change i < (levels V (t+1)).1 at hi
  constructor
  · exact fun h => ⟨t+1, hi, h⟩
  rintro ⟨a, ha, he'⟩
  rcases Nat.le_total a (t+1) with h | h
  · exact ((chain a (t+1) h).2 i ha).mp he'
  exact ((chain (t+1) a h).2 i hi).mpr he'

end OMA.S_mo_361038

namespace OMA.S_mo_361038

def Often (R : ℕ → Prop) := ∀ t, ∃ j, t ≤ j ∧ R j

variable [Truth]

theorem often_or {R S : ℕ → Prop} (h : Often (fun j => R j ∨ S j)) :
    Often R ∨ Often S := by
  rcases Decidable.em (Often R) with hr | hr
  · exact Or.inl hr
  right
  unfold Often at hr
  obtain ⟨m, hm⟩ := Decidable.not_forall.mp hr
  intro t
  obtain ⟨j, hj, he⟩ := h (t+m)
  exact ⟨j, by omega, he.resolve_left (fun e => hm ⟨j, by omega, e⟩)⟩

/-- Signal every point of every label P passing a fixed positive density
test on arbitrarily late blocks. The numerator tests only Y ∩ P. -/
def signal (Y : Set ℕ) : Set ℕ :=
  {n | ∃ k P, n ∈ P ∧ Often (Loud Y P k)}

theorem loud_up {Y Z P : Set ℕ} {k j : ℕ} (h : Loud Y P k j) (hy : Y ⊆ Z) :
    Loud Z P k j :=
  loud_mono h (fun _ _ e => e) (fun _ _ he => ⟨hy he.1, he.2⟩)

theorem signal_up {Y Z : Set ℕ} (hy : Y ⊆ Z) : signal Y ⊆ signal Z := by
  rintro n ⟨k, P, hP, h⟩
  refine ⟨k, P, hP, fun t => ?_⟩
  obtain ⟨j, hj, hh⟩ := h t
  exact ⟨j, hj, loud_up hh hy⟩

theorem signal_or {n : ℕ} {Y Z : Set ℕ} (h : n ∈ signal (Y ∪ Z)) :
    n ∈ signal Y ∨ n ∈ signal Z := by
  obtain ⟨k, P, hP, h⟩ := h
  have hf : Often (fun j => Loud Y P (k+k) j ∨ Loud Z P (k+k) j) := by
    intro t
    obtain ⟨j, hj, hh⟩ := h t
    exact ⟨j, hj, loud_split hh⟩
  rcases often_or hf with h' | h'
  · exact Or.inl ⟨_, _, hP, h'⟩
  exact Or.inr ⟨_, _, hP, h'⟩

/-- Every nonempty signal contains a point of the input. This will
allow the whole residual set to be added back to a preimage. -/
theorem signal_hit {n : ℕ} {Y : Set ℕ} (h : n ∈ signal Y) :
    ∃ i, i ∈ Y ∧ i ∈ signal Y := by
  obtain ⟨k, P, _, h⟩ := h
  obtain ⟨_, _, hj⟩ := h 0
  obtain ⟨i, hi, hp⟩ := loud_meets hj
  exact ⟨i, hi, _, _, hp, h⟩

def phi (Y : Set ℕ) := Y ∪ signal Y

theorem phi_up {Y Z : Set ℕ} (hy : Y ⊆ Z) : phi Y ⊆ phi Z :=
  fun _ hn => Or.imp (@hy _) (@signal_up _ _ _ hy _) hn

theorem phi_empty : phi ∅ = ∅ := by
  apply Set.ext
  intro n
  constructor
  · rintro (h|h)
    · exact h
    obtain ⟨_, h', _⟩ := signal_hit h
    exact h'
  exact fun h => Or.inl h

theorem phi_union (Y Z : Set ℕ) : phi (Y ∪ Z) = phi Y ∪ phi Z := by
  apply Set.ext
  intro n
  constructor
  · rintro (h|h)
    · exact Or.imp Or.inl Or.inl h
    exact Or.imp Or.inr Or.inr (signal_or h)
  exact Or.rec (fun e => phi_up (fun _ hx => Or.inl hx) e)
    (fun e => phi_up (fun _ hx => Or.inr hx) e)

theorem phi_changes : ∃ X, phi X ≠ X := by
  let X : Set ℕ := {i | 0 < i}
  have h : 0 ∈ signal X := by
    refine ⟨1, Set.univ, trivial, fun t => ⟨t+1, Nat.le_succ t, loud_tail _ (Nat.zero_lt_succ _)⟩⟩
  refine ⟨X, fun e => ?_⟩
  have h0 : 0 ∈ phi X := Or.inr h
  rw [e] at h0
  exact Nat.lt_irrefl _ h0

/-- Canonical witnesses, even for infinitely many requested output points. -/
def rate (Y : Set ℕ) (n : ℕ) :=
  least (fun k => ∃ P, n ∈ P ∧ Often (Loud Y P k))

def conditions (Y : Set ℕ) (n : ℕ) : Req :=
  fun P t => n ∈ P ∧ ∃ j, t ≤ j ∧ Loud Y P (rate Y n) j

def label (Y : Set ℕ) (n : ℕ) := pick (conditions Y n)

theorem label_ok {Y : Set ℕ} {n : ℕ} (hn : n ∈ signal Y) :
    n ∈ label Y n ∧ Often (Loud Y (label Y n) (rate Y n)) := by
  have ho : OpenReq (conditions Y n) := by
    rintro P t ⟨hp, j, hj, he⟩
    refine ⟨n + 1 + bound j, fun Q hQ => ⟨(hQ n (by omega)).mp hp, j, hj, ?_⟩⟩
    exact loud_local he (fun i hi => hQ i (by omega))
  obtain ⟨P, hp, h⟩ := least_ok (fun k => ∃ P, n ∈ P ∧ Often (Loud Y P k)) hn
  have hv := pick_ok ho ⟨P, fun t => ⟨hp, h t⟩⟩
  exact ⟨(hv 0).1, fun t => (hv t).2⟩

end OMA.S_mo_361038

namespace OMA.S_mo_361038

variable [Truth]

/-! ## Scheduling the slices

Service each point of signal Y arbitrarily often. Reserve a fresh
block each time and take just one slice of Y in it. -/

def request (t : ℕ) := least (fun n => ∃ r, tag n r = t)

theorem request_tag (n r : ℕ) : request (tag n r) = n := by
  obtain ⟨_, h⟩ := least_ok (fun i => ∃ a, tag i a = tag n r) ⟨n, r, rfl⟩
  exact (tag_eq h).1

def available (Y : Set ℕ) (n b j : ℕ) : Prop :=
  b < j ∧ (n ∈ signal Y → Loud Y (label Y n) (rate Y n) j)

def ticks (Y : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => least (available Y (request t) (ticks Y t))

def slot (Y : Set ℕ) (t : ℕ) := ticks Y (t+1)

theorem allocated (Y : Set ℕ) (t : ℕ) :
    available Y (request t) (ticks Y t) (slot Y t) := by
  apply least_ok (available Y (request t) (ticks Y t))
  rcases Decidable.em (request t ∈ signal Y) with h | h
  · obtain ⟨j, hj, h'⟩ := (label_ok h).2 (ticks Y t+1)
    exact ⟨j, hj, fun _ => h'⟩
  exact ⟨ticks Y t + 1, Nat.lt_succ_self _, fun e => (h e).elim⟩

theorem slot_high (Y : Set ℕ) (t : ℕ) : t ≤ slot Y t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => exact Nat.lt_of_le_of_lt ih (allocated Y (t+1)).1

theorem slot_inj (Y : Set ℕ) {a b : ℕ} (h : slot Y a = slot Y b) : a = b := by
  have inc : ∀ u v, u < v → slot Y u < slot Y v := by
    intro u v hv
    change u+1 ≤ v at hv
    induction hv with
    | refl => exact (allocated Y (u+1)).1
    | step _ ih => exact Nat.lt_trans ih (allocated Y _).1
  rcases Nat.lt_trichotomy a b with l | e | r
  · exact (Nat.ne_of_lt (inc a b l) h).elim
  · exact e
  exact (Nat.ne_of_lt (inc b a r) h.symm).elim

def action (Y : Set ℕ) (t v : ℕ) :=
  v < slot Y t+1 ∧ Loud (part Y (slot Y t) v) (Y ∩ label Y (request t))
    (rate Y (request t)) (slot Y t)

def digit (Y : Set ℕ) (t : ℕ) := least (action Y t)

theorem acted (Y : Set ℕ) (t : ℕ) (h : request t ∈ signal Y) :
    action Y t (digit Y t) :=
  least_ok (action Y t) (narrow ((allocated Y t).2 h))

def chosen (Y : Set ℕ) : Set ℕ :=
  {i | ∃ t, i ∈ part Y (slot Y t) (digit Y t)}

theorem chosen_sub (Y : Set ℕ) : chosen Y ⊆ Y := by
  rintro _ ⟨_, h, _⟩
  exact h

theorem single_digit (Y : Set ℕ) (j : ℕ) :
    ∃ v, ∀ x, pt j x ∈ chosen Y → x (word Y j) = v := by
  rcases Decidable.em (∃ a, slot Y a = j) with he | he
  · obtain ⟨a, ha⟩ := he
    refine ⟨digit Y a, ?_⟩
    rintro x ⟨t, _, y, hy, hv⟩
    have ht := (tag_eq hy).1
    change slot Y t = j at ht
    have et := slot_inj Y (ht.trans ha.symm)
    rw [ht] at hy hv
    rw [et] at hv
    exact (pack_eq (tag_eq hy).2 _ (word_lt Y j)).symm.trans hv
  refine ⟨0, ?_⟩
  rintro x ⟨t, _, y, hy, _⟩
  exact (he ⟨t, (tag_eq hy).1⟩).elim

theorem no_extra (Y : Set ℕ) : signal (chosen Y) ⊆ Y := by
  rintro n ⟨k, P, hn, h⟩
  apply Decidable.byContradiction
  intro he
  obtain ⟨j, hj, hh⟩ := h (n+1+k)
  obtain ⟨v, hv⟩ := single_digit Y j
  exact exclude he hn (by omega) (by omega) v hv hh

theorem covered (Y : Set ℕ) : Y ∩ signal Y ⊆ signal (chosen Y) := by
  rintro n ⟨hn, hs⟩
  refine ⟨rate Y n, Y ∩ label Y n, ⟨hn, (label_ok hs).1⟩, ?_⟩
  intro r
  let t := tag n r
  have e : request t = n := request_tag n r
  have ha := (acted Y t (by rw [e]; exact hs)).2
  rw [e] at ha
  exact ⟨slot Y t, Nat.le_trans (tag_ge n r) (slot_high Y t),
    loud_up ha (fun _ hx => ⟨t, hx⟩)⟩

end OMA.S_mo_361038

namespace OMA.S_mo_361038

variable [Truth]

def rest (Y : Set ℕ) : Set ℕ := {i | i ∈ Y ∧ i ∉ signal Y}

theorem quiet {Y : Set ℕ} {n : ℕ} (h : n ∈ signal (rest Y)) : False := by
  obtain ⟨i, hi, hs⟩ := signal_hit h
  exact hi.2 (signal_up (show rest Y ⊆ Y from fun _ e => e.1) hs)

def pre (Y : Set ℕ) := chosen Y ∪ rest Y

theorem right_inv (Y : Set ℕ) : phi (pre Y) = Y := by
  unfold pre
  rw [phi_union]
  apply Set.ext
  intro n
  constructor
  · rintro ((h|h)|(h|h))
    · exact chosen_sub Y h
    · exact no_extra Y h
    · exact h.1
    exact (quiet h).elim
  intro hn
  rcases Decidable.em (n ∈ signal Y) with hs|hs
  · exact Or.inl (Or.inr (covered Y ⟨hn, hs⟩))
  exact Or.inr (Or.inl ⟨hn, hs⟩)

end OMA.S_mo_361038

open OMA.S_mo_361038

theorem OMA.solution : type_of% @OMA.S_mo_361038.main := by
  intro dec
  let _ : Truth := ⟨dec⟩
  exact ⟨phi, fun _ _ h => Or.inl h, phi_empty, phi_union,
    fun Y => ⟨pre Y, right_inv Y⟩, phi_changes, pre, right_inv⟩
