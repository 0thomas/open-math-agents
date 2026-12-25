import OMAStatements.S_oeis_a188788_gf

open PowerSeries

namespace OMA.S_oeis_a188788_gf_Proof

open OMA.S_oeis_a188788_gf

private abbrev Vec4 := ℤ × ℤ × ℤ × ℤ

private def stepVec (d : Fin 8) : Vec4 :=
  match d.1 with
  | 0 => (1, 0, 0, 0)
  | 1 => (-1, 0, 0, 0)
  | 2 => (0, 1, 0, 0)
  | 3 => (0, -1, 0, 0)
  | 4 => (0, 0, 1, 0)
  | 5 => (0, 0, -1, 0)
  | 6 => (0, 0, 0, 1)
  | _ => (0, 0, 0, -1)

private def vadd (u v : Vec4) : Vec4 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

private def coordVec (v : Vec4) (c : Fin 4) : ℤ :=
  match c.1 with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2

private def vecOfFn (f : Fin 4 → ℤ) : Vec4 :=
  (f 0, f 1, f 2, f 3)

private lemma coordVec_0 (v : Vec4) : coordVec v 0 = v.1 := rfl
private lemma coordVec_1 (v : Vec4) : coordVec v 1 = v.2.1 := rfl
private lemma coordVec_2 (v : Vec4) : coordVec v 2 = v.2.2.1 := rfl
private lemma coordVec_3 (v : Vec4) : coordVec v 3 = v.2.2.2 := rfl

private lemma coordVec_vecOfFn (f : Fin 4 → ℤ) (c : Fin 4) :
    coordVec (vecOfFn f) c = f c := by
  fin_cases c <;> rfl

private lemma vec4_ext {u v : Vec4} (h : ∀ c : Fin 4, coordVec u c = coordVec v c) : u = v := by
  have h0 : u.1 = v.1 := by simpa only [coordVec_0] using h 0
  have h1 : u.2.1 = v.2.1 := by simpa only [coordVec_1] using h 1
  have h2 : u.2.2.1 = v.2.2.1 := by simpa only [coordVec_2] using h 2
  have h3 : u.2.2.2 = v.2.2.2 := by simpa only [coordVec_3] using h 3
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  simp only [Prod.mk.injEq]
  exact ⟨h0, h1, h2, h3⟩

private lemma coordVec_vadd (u v : Vec4) (c : Fin 4) :
    coordVec (vadd u v) c = coordVec u c + coordVec v c := by
  fin_cases c <;> rfl

private lemma stepVec_norm (d : Fin 8) :
    ∑ c : Fin 4, (coordVec (stepVec d) c).natAbs = 1 := by
  fin_cases d <;> decide

private lemma stepVec_injective : Function.Injective stepVec := by
  decide

private lemma gridAdj_iff_exists_step {n : ℕ} (u v : Fin 4 → Fin n) :
    GridAdj u v ↔ ∃ d : Fin 8, ∀ c : Fin 4, (v c : ℤ) = (u c : ℤ) + coordVec (stepVec d) c := by
  constructor
  · intro h
    unfold GridAdj at h
    rw [Fin.sum_univ_four] at h
    set a0 : ℤ := (u 0 : ℤ) - (v 0 : ℤ)
    set a1 : ℤ := (u 1 : ℤ) - (v 1 : ℤ)
    set a2 : ℤ := (u 2 : ℤ) - (v 2 : ℤ)
    set a3 : ℤ := (u 3 : ℤ) - (v 3 : ℤ)
    have hnat :
        (a0.natAbs = 1 ∧ a1.natAbs = 0 ∧ a2.natAbs = 0 ∧ a3.natAbs = 0) ∨
        (a0.natAbs = 0 ∧ a1.natAbs = 1 ∧ a2.natAbs = 0 ∧ a3.natAbs = 0) ∨
        (a0.natAbs = 0 ∧ a1.natAbs = 0 ∧ a2.natAbs = 1 ∧ a3.natAbs = 0) ∨
        (a0.natAbs = 0 ∧ a1.natAbs = 0 ∧ a2.natAbs = 0 ∧ a3.natAbs = 1) := by
      generalize a0.natAbs = k0, a1.natAbs = k1, a2.natAbs = k2, a3.natAbs = k3 at h ⊢
      omega
    have hcases :
        (a0.natAbs = 1 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0) ∨
        (a0 = 0 ∧ a1.natAbs = 1 ∧ a2 = 0 ∧ a3 = 0) ∨
        (a0 = 0 ∧ a1 = 0 ∧ a2.natAbs = 1 ∧ a3 = 0) ∨
        (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3.natAbs = 1) := by
      rcases hnat with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · exact Or.inl ⟨ha, Int.natAbs_eq_zero.mp hb, Int.natAbs_eq_zero.mp hc, Int.natAbs_eq_zero.mp hd⟩
      · exact Or.inr (Or.inl ⟨Int.natAbs_eq_zero.mp ha, hb, Int.natAbs_eq_zero.mp hc, Int.natAbs_eq_zero.mp hd⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb, hc, Int.natAbs_eq_zero.mp hd⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb, Int.natAbs_eq_zero.mp hc, hd⟩))
    rcases hcases with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    · rcases Int.natAbs_eq_iff.mp ha with hpos | hneg
      · refine ⟨1, fun c => ?_⟩
        match c with
        | 0 => change (v 0 : ℤ) = (u 0 : ℤ) + (-1); omega
        | 1 => change (v 1 : ℤ) = (u 1 : ℤ) + 0; omega
        | 2 => change (v 2 : ℤ) = (u 2 : ℤ) + 0; omega
        | 3 => change (v 3 : ℤ) = (u 3 : ℤ) + 0; omega
      · refine ⟨0, fun c => ?_⟩
        match c with
        | 0 => change (v 0 : ℤ) = (u 0 : ℤ) + 1; omega
        | 1 => change (v 1 : ℤ) = (u 1 : ℤ) + 0; omega
        | 2 => change (v 2 : ℤ) = (u 2 : ℤ) + 0; omega
        | 3 => change (v 3 : ℤ) = (u 3 : ℤ) + 0; omega
    · rcases Int.natAbs_eq_iff.mp hb with hpos | hneg
      · refine ⟨3, fun c => ?_⟩
        match c with
        | 0 => change (v 0 : ℤ) = (u 0 : ℤ) + 0; omega
        | 1 => change (v 1 : ℤ) = (u 1 : ℤ) + (-1); omega
        | 2 => change (v 2 : ℤ) = (u 2 : ℤ) + 0; omega
        | 3 => change (v 3 : ℤ) = (u 3 : ℤ) + 0; omega
      · refine ⟨2, fun c => ?_⟩
        match c with
        | 0 => change (v 0 : ℤ) = (u 0 : ℤ) + 0; omega
        | 1 => change (v 1 : ℤ) = (u 1 : ℤ) + 1; omega
        | 2 => change (v 2 : ℤ) = (u 2 : ℤ) + 0; omega
        | 3 => change (v 3 : ℤ) = (u 3 : ℤ) + 0; omega
    · rcases Int.natAbs_eq_iff.mp hc with hpos | hneg
      · refine ⟨5, fun c => ?_⟩
        match c with
        | 0 => change (v 0 : ℤ) = (u 0 : ℤ) + 0; omega
        | 1 => change (v 1 : ℤ) = (u 1 : ℤ) + 0; omega
        | 2 => change (v 2 : ℤ) = (u 2 : ℤ) + (-1); omega
        | 3 => change (v 3 : ℤ) = (u 3 : ℤ) + 0; omega
      · refine ⟨4, fun c => ?_⟩
        match c with
        | 0 => change (v 0 : ℤ) = (u 0 : ℤ) + 0; omega
        | 1 => change (v 1 : ℤ) = (u 1 : ℤ) + 0; omega
        | 2 => change (v 2 : ℤ) = (u 2 : ℤ) + 1; omega
        | 3 => change (v 3 : ℤ) = (u 3 : ℤ) + 0; omega
    · rcases Int.natAbs_eq_iff.mp hd with hpos | hneg
      · refine ⟨7, fun c => ?_⟩
        match c with
        | 0 => change (v 0 : ℤ) = (u 0 : ℤ) + 0; omega
        | 1 => change (v 1 : ℤ) = (u 1 : ℤ) + 0; omega
        | 2 => change (v 2 : ℤ) = (u 2 : ℤ) + 0; omega
        | 3 => change (v 3 : ℤ) = (u 3 : ℤ) + (-1); omega
      · refine ⟨6, fun c => ?_⟩
        match c with
        | 0 => change (v 0 : ℤ) = (u 0 : ℤ) + 0; omega
        | 1 => change (v 1 : ℤ) = (u 1 : ℤ) + 0; omega
        | 2 => change (v 2 : ℤ) = (u 2 : ℤ) + 0; omega
        | 3 => change (v 3 : ℤ) = (u 3 : ℤ) + 1; omega
  · rintro ⟨d, hd⟩
    unfold GridAdj
    have hsub : ∀ c : Fin 4, ((u c : ℤ) - (v c : ℤ)).natAbs = (coordVec (stepVec d) c).natAbs := by
      intro c
      have hc := hd c
      have : (u c : ℤ) - (v c : ℤ) = -coordVec (stepVec d) c := by omega
      rw [this, Int.natAbs_neg]
    simp_rw [hsub]
    exact stepVec_norm d

private def relPos (d0 d1 d2 d3 : Fin 8) : Fin 5 → Vec4
  | ⟨0, _⟩ => (0, 0, 0, 0)
  | ⟨1, _⟩ => stepVec d0
  | ⟨2, _⟩ => vadd (stepVec d0) (stepVec d1)
  | ⟨3, _⟩ => vadd (vadd (stepVec d0) (stepVec d1)) (stepVec d2)
  | ⟨4, _⟩ => vadd (vadd (vadd (stepVec d0) (stepVec d1)) (stepVec d2)) (stepVec d3)

private def validRel (d0 d1 d2 d3 : Fin 8) : Bool :=
  let p0 : Vec4 := (0, 0, 0, 0)
  let p1 := stepVec d0
  let p2 := vadd p1 (stepVec d1)
  let p3 := vadd p2 (stepVec d2)
  let p4 := vadd p3 (stepVec d3)
  decide (p1 ≠ p0 ∧ p2 ≠ p0 ∧ p2 ≠ p1 ∧ p3 ≠ p0 ∧ p3 ≠ p1 ∧ p3 ≠ p2 ∧
          p4 ≠ p0 ∧ p4 ≠ p1 ∧ p4 ≠ p2 ∧ p4 ≠ p3)

private lemma validRel_iff_injective (d0 d1 d2 d3 : Fin 8) :
    validRel d0 d1 d2 d3 = true ↔ Function.Injective (relPos d0 d1 d2 d3) := by
  unfold validRel
  rw [decide_eq_true_iff]
  constructor
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp [relPos] at hij ⊢
    all_goals first
      | exact absurd hij h.1
      | exact absurd hij.symm h.1
      | exact absurd hij h.2.1
      | exact absurd hij.symm h.2.1
      | exact absurd hij h.2.2.1
      | exact absurd hij.symm h.2.2.1
      | exact absurd hij h.2.2.2.1
      | exact absurd hij.symm h.2.2.2.1
      | exact absurd hij h.2.2.2.2.1
      | exact absurd hij.symm h.2.2.2.2.1
      | exact absurd hij h.2.2.2.2.2.1
      | exact absurd hij.symm h.2.2.2.2.2.1
      | exact absurd hij h.2.2.2.2.2.2.1
      | exact absurd hij.symm h.2.2.2.2.2.2.1
      | exact absurd hij h.2.2.2.2.2.2.2.1
      | exact absurd hij.symm h.2.2.2.2.2.2.2.1
      | exact absurd hij h.2.2.2.2.2.2.2.2.1
      | exact absurd hij.symm h.2.2.2.2.2.2.2.2.1
      | exact absurd hij h.2.2.2.2.2.2.2.2.2
      | exact absurd hij.symm h.2.2.2.2.2.2.2.2.2
  · intro hinj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact absurd (hinj (a₁ := 1) (a₂ := 0) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := 2) (a₂ := 0) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := 2) (a₂ := 1) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := 3) (a₂ := 0) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := 3) (a₂ := 1) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := 3) (a₂ := 2) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := 4) (a₂ := 0) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := 4) (a₂ := 1) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := 4) (a₂ := 2) h) (by decide)
    · intro h; exact absurd (hinj (a₁ := 4) (a₂ := 3) h) (by decide)

private def min5 (a b c d e : ℤ) : ℤ := min a (min b (min c (min d e)))
private def max5 (a b c d e : ℤ) : ℤ := max a (max b (max c (max d e)))

private def loCoord (d0 d1 d2 d3 : Fin 8) (c : Fin 4) : ℕ :=
  (-min5 (coordVec (relPos d0 d1 d2 d3 0) c)
         (coordVec (relPos d0 d1 d2 d3 1) c)
         (coordVec (relPos d0 d1 d2 d3 2) c)
         (coordVec (relPos d0 d1 d2 d3 3) c)
         (coordVec (relPos d0 d1 d2 d3 4) c)).toNat

private def hiCoord (d0 d1 d2 d3 : Fin 8) (c : Fin 4) : ℕ :=
  (max5 (coordVec (relPos d0 d1 d2 d3 0) c)
        (coordVec (relPos d0 d1 d2 d3 1) c)
        (coordVec (relPos d0 d1 d2 d3 2) c)
        (coordVec (relPos d0 d1 d2 d3 3) c)
        (coordVec (relPos d0 d1 d2 d3 4) c)).toNat

private def spanCoord (d0 d1 d2 d3 : Fin 8) (c : Fin 4) : ℕ :=
  loCoord d0 d1 d2 d3 c + hiCoord d0 d1 d2 d3 c

private lemma min5_le_zero (b c d e : ℤ) : min5 0 b c d e ≤ 0 := by
  unfold min5
  exact min_le_left _ _

private lemma zero_le_max5 (b c d e : ℤ) : 0 ≤ max5 0 b c d e := by
  unfold max5
  exact le_max_left _ _

private lemma loCoord_spec (d0 d1 d2 d3 : Fin 8) (c : Fin 4) (x : ℤ) :
    (∀ k : Fin 5, 0 ≤ x + coordVec (relPos d0 d1 d2 d3 k) c) ↔
      (loCoord d0 d1 d2 d3 c : ℤ) ≤ x := by
  have h0 : coordVec (relPos d0 d1 d2 d3 0) c = 0 := by
    fin_cases c <;> rfl
  have hmin_nonpos : min5 (coordVec (relPos d0 d1 d2 d3 0) c)
      (coordVec (relPos d0 d1 d2 d3 1) c)
      (coordVec (relPos d0 d1 d2 d3 2) c)
      (coordVec (relPos d0 d1 d2 d3 3) c)
      (coordVec (relPos d0 d1 d2 d3 4) c) ≤ 0 := by
    rw [h0]
    exact min5_le_zero _ _ _ _
  have hlo : (loCoord d0 d1 d2 d3 c : ℤ) =
      -min5 (coordVec (relPos d0 d1 d2 d3 0) c)
            (coordVec (relPos d0 d1 d2 d3 1) c)
            (coordVec (relPos d0 d1 d2 d3 2) c)
            (coordVec (relPos d0 d1 d2 d3 3) c)
            (coordVec (relPos d0 d1 d2 d3 4) c) := by
    unfold loCoord
    exact Int.toNat_of_nonneg (by omega)
  rw [hlo]
  unfold min5
  constructor
  · intro hk
    have h0' := hk 0
    have h1' := hk 1
    have h2' := hk 2
    have h3' := hk 3
    have h4' := hk 4
    omega
  · intro hx k
    match k with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 => omega
    | 4 => omega

private lemma hiCoord_spec (d0 d1 d2 d3 : Fin 8) (c : Fin 4) (n : ℕ) (x : ℤ) :
    (∀ k : Fin 5, x + coordVec (relPos d0 d1 d2 d3 k) c < (n : ℤ)) ↔
      x + (hiCoord d0 d1 d2 d3 c : ℤ) < (n : ℤ) := by
  have h0 : coordVec (relPos d0 d1 d2 d3 0) c = 0 := by
    fin_cases c <;> rfl
  have hmax_nonneg : 0 ≤ max5 (coordVec (relPos d0 d1 d2 d3 0) c)
      (coordVec (relPos d0 d1 d2 d3 1) c)
      (coordVec (relPos d0 d1 d2 d3 2) c)
      (coordVec (relPos d0 d1 d2 d3 3) c)
      (coordVec (relPos d0 d1 d2 d3 4) c) := by
    rw [h0]
    exact zero_le_max5 _ _ _ _
  have hhi : (hiCoord d0 d1 d2 d3 c : ℤ) =
      max5 (coordVec (relPos d0 d1 d2 d3 0) c)
           (coordVec (relPos d0 d1 d2 d3 1) c)
           (coordVec (relPos d0 d1 d2 d3 2) c)
           (coordVec (relPos d0 d1 d2 d3 3) c)
           (coordVec (relPos d0 d1 d2 d3 4) c) := by
    unfold hiCoord
    exact Int.toNat_of_nonneg hmax_nonneg
  rw [hhi]
  unfold max5
  constructor
  · intro hk
    have h0' := hk 0
    have h1' := hk 1
    have h2' := hk 2
    have h3' := hk 3
    have h4' := hk 4
    omega
  · intro hx k
    match k with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 => omega
    | 4 => omega

private abbrev WalkSet (n : ℕ) :=
  {w : Fin 5 → (Fin 4 → Fin n) //
    Function.Injective w ∧ ∀ i : Fin 4, GridAdj (w i.castSucc) (w i.succ)}

private abbrev ValidDS :=
  {ds : Fin 8 × Fin 8 × Fin 8 × Fin 8 // validRel ds.1 ds.2.1 ds.2.2.1 ds.2.2.2 = true}

private lemma sigma_fin_ext {α : Type*} {f : α → Fin 4 → ℕ}
    {a b : α} {x : ∀ c, Fin (f a c)} {y : ∀ c, Fin (f b c)}
    (h1 : a = b) (h2 : ∀ c, (x c).1 = (y c).1) :
    (⟨a, x⟩ : Σ u, ∀ c, Fin (f u c)) = ⟨b, y⟩ := by
  subst h1
  congr 1
  funext c
  exact Fin.ext (h2 c)

private noncomputable def chooseStep {n : ℕ} (w : WalkSet n) (i : Fin 4) : Fin 8 :=
  Classical.choose ((gridAdj_iff_exists_step _ _).mp (w.2.2 i))

private lemma chooseStep_spec {n : ℕ} (w : WalkSet n) (i : Fin 4) (c : Fin 4) :
    (w.1 i.succ c : ℤ) = (w.1 i.castSucc c : ℤ) + coordVec (stepVec (chooseStep w i)) c :=
  Classical.choose_spec ((gridAdj_iff_exists_step _ _).mp (w.2.2 i)) c

private lemma walk_pos {n : ℕ} (w : WalkSet n) (k : Fin 5) (c : Fin 4) :
    (w.1 k c : ℤ) = (w.1 0 c : ℤ) +
      coordVec (relPos (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) k) c := by
  have hd0 : (w.1 1 c : ℤ) = (w.1 0 c : ℤ) + coordVec (stepVec (chooseStep w 0)) c :=
    chooseStep_spec w 0 c
  have hd1 : (w.1 2 c : ℤ) = (w.1 1 c : ℤ) + coordVec (stepVec (chooseStep w 1)) c :=
    chooseStep_spec w 1 c
  have hd2 : (w.1 3 c : ℤ) = (w.1 2 c : ℤ) + coordVec (stepVec (chooseStep w 2)) c :=
    chooseStep_spec w 2 c
  have hd3 : (w.1 4 c : ℤ) = (w.1 3 c : ℤ) + coordVec (stepVec (chooseStep w 3)) c :=
    chooseStep_spec w 3 c
  match k with
  | 0 =>
    have hz : coordVec (relPos (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) 0) c = 0 := by
      match c with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    rw [hz, add_zero]
  | 1 => exact hd0
  | 2 =>
    change (w.1 2 c : ℤ) = (w.1 0 c : ℤ) +
      coordVec (vadd (stepVec (chooseStep w 0)) (stepVec (chooseStep w 1))) c
    rw [coordVec_vadd]; omega
  | 3 =>
    change (w.1 3 c : ℤ) = (w.1 0 c : ℤ) +
      coordVec (vadd (vadd (stepVec (chooseStep w 0)) (stepVec (chooseStep w 1))) (stepVec (chooseStep w 2))) c
    rw [coordVec_vadd, coordVec_vadd]; omega
  | 4 =>
    change (w.1 4 c : ℤ) = (w.1 0 c : ℤ) +
      coordVec (vadd (vadd (vadd (stepVec (chooseStep w 0)) (stepVec (chooseStep w 1)))
        (stepVec (chooseStep w 2))) (stepVec (chooseStep w 3))) c
    rw [coordVec_vadd, coordVec_vadd, coordVec_vadd]; omega

private lemma walk_valid {n : ℕ} (w : WalkSet n) :
    validRel (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) = true := by
  rw [validRel_iff_injective]
  intro i j hij
  apply w.2.1
  funext c
  apply Fin.ext
  have hi := walk_pos w i c
  have hj := walk_pos w j c
  rw [hij] at hi
  omega

private lemma walk_start_lt {n : ℕ} (w : WalkSet n) (c : Fin 4) :
    (w.1 0 c).1 - loCoord (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) c <
      n - spanCoord (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) c := by
  have hlo : (loCoord (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) c : ℤ) ≤
      (w.1 0 c : ℤ) := by
    rw [← loCoord_spec]
    intro k
    rw [← walk_pos w k c]
    exact Int.natCast_nonneg _
  have hhi : (w.1 0 c : ℤ) +
      (hiCoord (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) c : ℤ) < (n : ℤ) := by
    rw [← hiCoord_spec]
    intro k
    rw [← walk_pos w k c]
    exact Int.ofNat_lt.mpr (w.1 k c).isLt
  unfold spanCoord
  omega

private noncomputable def walkToData (n : ℕ) (w : WalkSet n) :
    Σ ds : ValidDS, ∀ c : Fin 4, Fin (n - spanCoord ds.1.1 ds.1.2.1 ds.1.2.2.1 ds.1.2.2.2 c) :=
  ⟨⟨(chooseStep w 0, chooseStep w 1, chooseStep w 2, chooseStep w 3), walk_valid w⟩,
    fun c => ⟨(w.1 0 c).1 - loCoord (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) c,
      walk_start_lt w c⟩⟩

private def dataToWalk (n : ℕ)
    (p : Σ ds : ValidDS, ∀ c : Fin 4, Fin (n - spanCoord ds.1.1 ds.1.2.1 ds.1.2.2.1 ds.1.2.2.2 c)) :
    WalkSet n := by
  rcases p with ⟨⟨⟨d0, d1, d2, d3⟩, hval⟩, x0⟩
  let w : Fin 5 → Fin 4 → Fin n := fun k c =>
    ⟨((x0 c).1 + loCoord d0 d1 d2 d3 c + coordVec (relPos d0 d1 d2 d3 k) c).toNat, by
      have hxlt : (x0 c).1 < n - (loCoord d0 d1 d2 d3 c + hiCoord d0 d1 d2 d3 c) := (x0 c).isLt
      have hnonneg :
          0 ≤ ((x0 c).1 + loCoord d0 d1 d2 d3 c : ℤ) + coordVec (relPos d0 d1 d2 d3 k) c :=
        (loCoord_spec d0 d1 d2 d3 c _).mpr (by omega) k
      have hlt :
          ((x0 c).1 + loCoord d0 d1 d2 d3 c : ℤ) + coordVec (relPos d0 d1 d2 d3 k) c < (n : ℤ) :=
        (hiCoord_spec d0 d1 d2 d3 c n _).mpr (by omega) k
      omega⟩
  have hw_coe : ∀ k : Fin 5, ∀ c : Fin 4,
      (w k c : ℤ) = ((x0 c).1 + loCoord d0 d1 d2 d3 c : ℤ) + coordVec (relPos d0 d1 d2 d3 k) c := by
    intro k c
    have hxlt : (x0 c).1 < n - (loCoord d0 d1 d2 d3 c + hiCoord d0 d1 d2 d3 c) := (x0 c).isLt
    have hnonneg :
        0 ≤ ((x0 c).1 + loCoord d0 d1 d2 d3 c : ℤ) + coordVec (relPos d0 d1 d2 d3 k) c :=
      (loCoord_spec d0 d1 d2 d3 c _).mpr (by omega) k
    change (((((x0 c).1 + loCoord d0 d1 d2 d3 c : ℤ) + coordVec (relPos d0 d1 d2 d3 k) c).toNat : ℕ) : ℤ) = _
    exact Int.toNat_of_nonneg hnonneg
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    have hinj := (validRel_iff_injective d0 d1 d2 d3).mp hval
    apply hinj
    apply vec4_ext
    intro c
    have hc : (w i c : ℤ) = (w j c : ℤ) := congrArg (fun a : Fin n => (a : ℤ)) (congrFun hij c)
    rw [hw_coe i c, hw_coe j c] at hc
    omega
  · intro i
    rw [gridAdj_iff_exists_step]
    fin_cases i
    · refine ⟨d0, fun c => ?_⟩
      change (w 1 c : ℤ) = (w 0 c : ℤ) + coordVec (stepVec d0) c
      rw [hw_coe 1 c, hw_coe 0 c]
      have hz : coordVec (relPos d0 d1 d2 d3 0) c = 0 := by
        match c with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      rw [hz, add_zero]
      rfl
    · refine ⟨d1, fun c => ?_⟩
      change (w 2 c : ℤ) = (w 1 c : ℤ) + coordVec (stepVec d1) c
      rw [hw_coe 2 c, hw_coe 1 c]
      simp only [relPos, coordVec_vadd]; omega
    · refine ⟨d2, fun c => ?_⟩
      change (w 3 c : ℤ) = (w 2 c : ℤ) + coordVec (stepVec d2) c
      rw [hw_coe 3 c, hw_coe 2 c]
      simp only [relPos, coordVec_vadd]; omega
    · refine ⟨d3, fun c => ?_⟩
      change (w 4 c : ℤ) = (w 3 c : ℤ) + coordVec (stepVec d3) c
      rw [hw_coe 4 c, hw_coe 3 c]
      simp only [relPos, coordVec_vadd]; omega

private lemma dataToWalk_coe (n : ℕ) (d0 d1 d2 d3 : Fin 8) (hval : validRel d0 d1 d2 d3 = true)
    (x0 : ∀ c : Fin 4, Fin (n - spanCoord d0 d1 d2 d3 c)) (k : Fin 5) (c : Fin 4) :
    ((dataToWalk n ⟨⟨(d0, d1, d2, d3), hval⟩, x0⟩).1 k c : ℤ) =
      ((x0 c).1 + loCoord d0 d1 d2 d3 c : ℤ) + coordVec (relPos d0 d1 d2 d3 k) c := by
  have hxlt : (x0 c).1 < n - (loCoord d0 d1 d2 d3 c + hiCoord d0 d1 d2 d3 c) := (x0 c).isLt
  have hnonneg :
      0 ≤ ((x0 c).1 + loCoord d0 d1 d2 d3 c : ℤ) + coordVec (relPos d0 d1 d2 d3 k) c :=
    (loCoord_spec d0 d1 d2 d3 c _).mpr (by omega) k
  change (((((x0 c).1 + loCoord d0 d1 d2 d3 c : ℤ) + coordVec (relPos d0 d1 d2 d3 k) c).toNat : ℕ) : ℤ) = _
  exact Int.toNat_of_nonneg hnonneg

private noncomputable def walkEquiv (n : ℕ) :
    WalkSet n ≃ Σ ds : ValidDS, ∀ c : Fin 4, Fin (n - spanCoord ds.1.1 ds.1.2.1 ds.1.2.2.1 ds.1.2.2.2 c) where
  toFun := walkToData n
  invFun := dataToWalk n
  left_inv w := by
    apply Subtype.ext
    funext k c
    apply Fin.ext
    have hcoe := dataToWalk_coe n (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3)
      (walkToData n w).1.2 (walkToData n w).2 k c
    have hlo : (loCoord (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) c : ℤ) ≤ (w.1 0 c : ℤ) := by
      rw [← loCoord_spec]
      intro k'
      rw [← walk_pos w k' c]
      exact Int.natCast_nonneg _
    have hk := walk_pos w k c
    have hsub : ((walkToData n w).2 c).1 = (w.1 0 c).1 -
        loCoord (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) c := rfl
    rw [hsub] at hcoe
    change ((dataToWalk n (walkToData n w)).1 k c).1 = (w.1 k c).1
    have hcoe' : ((dataToWalk n (walkToData n w)).1 k c : ℤ) = (w.1 k c : ℤ) := by
      change ((dataToWalk n ⟨⟨(chooseStep w 0, chooseStep w 1, chooseStep w 2, chooseStep w 3),
        (walkToData n w).1.2⟩, (walkToData n w).2⟩).1 k c : ℤ) = (w.1 k c : ℤ)
      rw [hcoe]
      omega
    exact Int.ofNat.inj hcoe'
  right_inv p := by
    rcases p with ⟨⟨⟨d0, d1, d2, d3⟩, hval⟩, x0⟩
    let w := dataToWalk n ⟨⟨(d0, d1, d2, d3), hval⟩, x0⟩
    have hw_coe := dataToWalk_coe n d0 d1 d2 d3 hval x0
    have hstep_uniq : ∀ (d d' : Fin 8) (u v : Fin 4 → Fin n),
        (∀ c, (v c : ℤ) = (u c : ℤ) + coordVec (stepVec d) c) →
        (∀ c, (v c : ℤ) = (u c : ℤ) + coordVec (stepVec d') c) →
        d = d' := by
      intro d d' u v h1 h2
      apply stepVec_injective
      apply vec4_ext
      intro c
      have hc1 := h1 c
      have hc2 := h2 c
      omega
    have e0 : chooseStep w 0 = d0 := hstep_uniq _ _ (w.1 0) (w.1 1) (chooseStep_spec w 0) (fun c => by
      rw [hw_coe 1 c, hw_coe 0 c]; fin_cases c <;> simp [relPos, coordVec])
    have e1 : chooseStep w 1 = d1 := hstep_uniq _ _ (w.1 1) (w.1 2) (chooseStep_spec w 1) (fun c => by
      rw [hw_coe 2 c, hw_coe 1 c]; simp [relPos, coordVec_vadd]; omega)
    have e2 : chooseStep w 2 = d2 := hstep_uniq _ _ (w.1 2) (w.1 3) (chooseStep_spec w 2) (fun c => by
      rw [hw_coe 3 c, hw_coe 2 c]; simp [relPos, coordVec_vadd]; omega)
    have e3 : chooseStep w 3 = d3 := hstep_uniq _ _ (w.1 3) (w.1 4) (chooseStep_spec w 3) (fun c => by
      rw [hw_coe 4 c, hw_coe 3 c]; simp [relPos, coordVec_vadd]; omega)
    dsimp only [walkToData]
    refine sigma_fin_ext
      (f := fun ds : ValidDS => fun c : Fin 4 => n - spanCoord ds.1.1 ds.1.2.1 ds.1.2.2.1 ds.1.2.2.2 c) ?_ ?_
    · apply Subtype.ext
      change (chooseStep w 0, chooseStep w 1, chooseStep w 2, chooseStep w 3) = (d0, d1, d2, d3)
      simp [e0, e1, e2, e3]
    · intro c
      change (w.1 0 c).1 - loCoord (chooseStep w 0) (chooseStep w 1) (chooseStep w 2) (chooseStep w 3) c = (x0 c).1
      rw [e0, e1, e2, e3]
      have hc : (w.1 0 c : ℤ) = ((x0 c).1 + loCoord d0 d1 d2 d3 c : ℤ) + coordVec (relPos d0 d1 d2 d3 0) c :=
        hw_coe 0 c
      have hz : coordVec (relPos d0 d1 d2 d3 0) c = 0 := by
        match c with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      rw [hz, add_zero] at hc
      have hnat : (w.1 0 c).1 = (x0 c).1 + loCoord d0 d1 d2 d3 c := by exact_mod_cast hc
      rw [hnat, Nat.add_sub_cancel]

private lemma a_eq_sum (n : ℕ) :
    a n = ∑ ds : Fin 8 × Fin 8 × Fin 8 × Fin 8,
      if validRel ds.1 ds.2.1 ds.2.2.1 ds.2.2.2 = true then
        (n - spanCoord ds.1 ds.2.1 ds.2.2.1 ds.2.2.2 0) *
        (n - spanCoord ds.1 ds.2.1 ds.2.2.1 ds.2.2.2 1) *
        (n - spanCoord ds.1 ds.2.1 ds.2.2.1 ds.2.2.2 2) *
        (n - spanCoord ds.1 ds.2.1 ds.2.2.1 ds.2.2.2 3)
      else 0 := by
  unfold a
  change Nat.card (WalkSet n) = _
  rw [Nat.card_congr (walkEquiv n), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_four]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x : ValidDS => x.1)
    (fun x : Fin 8 × Fin 8 × Fin 8 × Fin 8 =>
      if h : validRel x.1 x.2.1 x.2.2.1 x.2.2.2 = true then ⟨x, h⟩ else ⟨(0, 0, 0, 0), by decide⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp [x.2]
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    simp [x.2]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hx]
  · intro x _
    ring

-- Now sort a 4-tuple of natural numbers descending via a 5-comparator network
private def sort2 (a b : ℕ) : ℕ × ℕ := if a ≥ b then (a, b) else (b, a)

private def sort4 (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a1, b1) := sort2 a b
  let (c1, d1) := sort2 c d
  let (a2, c2) := sort2 a1 c1
  let (b2, d2) := sort2 b1 d1
  let (b3, c3) := sort2 b2 c2
  (a2, b3, c3, d2)

private lemma prod_sort2 (n a b : ℕ) :
    (n - (sort2 a b).1) * (n - (sort2 a b).2) = (n - a) * (n - b) := by
  unfold sort2
  split_ifs <;> ring

private lemma prod_sort4 (n a b c d : ℕ) :
    let s := sort4 a b c d
    (n - s.1) * (n - s.2.1) * (n - s.2.2.1) * (n - s.2.2.2) =
      (n - a) * (n - b) * (n - c) * (n - d) := by
  unfold sort4
  dsimp only
  have h5 := prod_sort2 n (sort2 (sort2 a b).2 (sort2 c d).2).1 (sort2 (sort2 a b).1 (sort2 c d).1).2
  have h4 := prod_sort2 n (sort2 a b).2 (sort2 c d).2
  have h3 := prod_sort2 n (sort2 a b).1 (sort2 c d).1
  have h2 := prod_sort2 n c d
  have h1 := prod_sort2 n a b
  calc (n - (sort2 (sort2 a b).1 (sort2 c d).1).1) *
        (n - (sort2 (sort2 (sort2 a b).2 (sort2 c d).2).1 (sort2 (sort2 a b).1 (sort2 c d).1).2).1) *
        (n - (sort2 (sort2 (sort2 a b).2 (sort2 c d).2).1 (sort2 (sort2 a b).1 (sort2 c d).1).2).2) *
        (n - (sort2 (sort2 a b).2 (sort2 c d).2).2)
      = (n - (sort2 (sort2 a b).1 (sort2 c d).1).1) *
        ((n - (sort2 (sort2 (sort2 a b).2 (sort2 c d).2).1 (sort2 (sort2 a b).1 (sort2 c d).1).2).1) *
         (n - (sort2 (sort2 (sort2 a b).2 (sort2 c d).2).1 (sort2 (sort2 a b).1 (sort2 c d).1).2).2)) *
        (n - (sort2 (sort2 a b).2 (sort2 c d).2).2) := by ring
    _ = (n - (sort2 (sort2 a b).1 (sort2 c d).1).1) *
        ((n - (sort2 (sort2 a b).2 (sort2 c d).2).1) * (n - (sort2 (sort2 a b).1 (sort2 c d).1).2)) *
        (n - (sort2 (sort2 a b).2 (sort2 c d).2).2) := by rw [h5]
    _ = ((n - (sort2 (sort2 a b).1 (sort2 c d).1).1) * (n - (sort2 (sort2 a b).1 (sort2 c d).1).2)) *
        ((n - (sort2 (sort2 a b).2 (sort2 c d).2).1) * (n - (sort2 (sort2 a b).2 (sort2 c d).2).2)) := by ring
    _ = ((n - (sort2 a b).1) * (n - (sort2 c d).1)) *
        ((n - (sort2 a b).2) * (n - (sort2 c d).2)) := by rw [h3, h4]
    _ = ((n - (sort2 a b).1) * (n - (sort2 a b).2)) *
        ((n - (sort2 c d).1) * (n - (sort2 c d).2)) := by ring
    _ = ((n - a) * (n - b)) * ((n - c) * (n - d)) := by rw [h1, h2]
    _ = (n - a) * (n - b) * (n - c) * (n - d) := by ring

-- Hyperoctahedral symmetry mapping step 0 to any d0 : Fin 8
-- Maps coordinate 0 <-> d0.1 / 2 and flips sign if d0.1 is odd
private def symStep (d0 d : Fin 8) : Fin 8 :=
  let c0 := d0.1 / 2
  let s0 := d0.1 % 2
  let c := d.1 / 2
  let s := d.1 % 2
  let c' := if c = 0 then c0 else if c = c0 then 0 else c
  let s' := if c = 0 then (s + s0) % 2 else s
  ⟨2 * c' + s', by
    have hd0 : d0.1 < 8 := d0.isLt
    have hd : d.1 < 8 := d.isLt
    dsimp only [c', s', c0, s0, c, s]
    split_ifs <;> omega⟩

private lemma symStep_zero (d0 : Fin 8) : symStep d0 0 = d0 := by
  fin_cases d0 <;> decide

private lemma symStep_inj (d0 : Fin 8) : Function.Injective (symStep d0) := by
  intro a b h
  fin_cases d0 <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private noncomputable def symStepEquiv (d0 : Fin 8) : Fin 8 ≃ Fin 8 :=
  Equiv.ofBijective (symStep d0) (Finite.injective_iff_bijective.mp (symStep_inj d0))

-- Action of symStep d0 on Vec4
private def symVec (d0 : Fin 8) (v : Vec4) : Vec4 :=
  let (v0, v1, v2, v3) := v
  match d0.1 with
  | 0 => (v0, v1, v2, v3)
  | 1 => (-v0, v1, v2, v3)
  | 2 => (v1, v0, v2, v3)
  | 3 => (v1, -v0, v2, v3)
  | 4 => (v2, v1, v0, v3)
  | 5 => (v2, v1, -v0, v3)
  | 6 => (v3, v1, v2, v0)
  | _ => (v3, v1, v2, -v0)

private lemma symVec_stepVec (d0 d : Fin 8) :
    symVec d0 (stepVec d) = stepVec (symStep d0 d) := by
  fin_cases d0 <;> fin_cases d <;> decide

private lemma symVec_vadd (d0 : Fin 8) (u v : Vec4) :
    symVec d0 (vadd u v) = vadd (symVec d0 u) (symVec d0 v) := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  fin_cases d0 <;> simp [symVec, vadd] <;> ring_nf

private lemma symVec_injective (d0 : Fin 8) : Function.Injective (symVec d0) := by
  rintro ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩ h
  fin_cases d0 <;> simp [symVec] at h <;> rcases h with ⟨h0, h1, h2, h3⟩ <;> simp <;> omega

private lemma relPos_sym (d0 d1 d2 d3 : Fin 8) (k : Fin 5) :
    relPos d0 (symStep d0 d1) (symStep d0 d2) (symStep d0 d3) k =
      symVec d0 (relPos 0 d1 d2 d3 k) := by
  have h0 : stepVec d0 = symVec d0 (stepVec 0) := by
    rw [symVec_stepVec, symStep_zero]
  fin_cases k
  · fin_cases d0 <;> simp [relPos, symVec]
  · simp [relPos, h0]
  · simp [relPos, h0, symVec_vadd, symVec_stepVec]
  · simp [relPos, h0, symVec_vadd, symVec_stepVec]
  · simp [relPos, h0, symVec_vadd, symVec_stepVec]

private lemma validRel_sym (d0 d1 d2 d3 : Fin 8) :
    validRel d0 (symStep d0 d1) (symStep d0 d2) (symStep d0 d3) = validRel 0 d1 d2 d3 := by
  by_cases h : validRel 0 d1 d2 d3 = true
  · rw [h, validRel_iff_injective]
    have hinj := (validRel_iff_injective 0 d1 d2 d3).mp h
    intro i j hij
    rw [relPos_sym, relPos_sym] at hij
    exact hinj (symVec_injective d0 hij)
  · have hfalse : validRel 0 d1 d2 d3 = false := Bool.eq_false_iff.mpr h
    rw [hfalse, Bool.eq_false_iff]
    intro htrue
    apply h
    rw [validRel_iff_injective] at htrue ⊢
    intro i j hij
    apply htrue
    rw [relPos_sym, relPos_sym, hij]

private lemma min5_neg (a b c d e : ℤ) : min5 (-a) (-b) (-c) (-d) (-e) = -max5 a b c d e := by
  unfold min5 max5
  simp only [min_neg_neg]

private lemma max5_neg (a b c d e : ℤ) : max5 (-a) (-b) (-c) (-d) (-e) = -min5 a b c d e := by
  unfold min5 max5
  simp only [max_neg_neg]

private lemma span_neg_eq (a b c d e : ℤ) :
    (-min5 (-a) (-b) (-c) (-d) (-e)).toNat + (max5 (-a) (-b) (-c) (-d) (-e)).toNat =
      (-min5 a b c d e).toNat + (max5 a b c d e).toNat := by
  rw [min5_neg, max5_neg, neg_neg, add_comm]

private lemma prodSpan_sym (n : ℕ) (d0 d1 d2 d3 : Fin 8) :
    (n - spanCoord d0 (symStep d0 d1) (symStep d0 d2) (symStep d0 d3) 0) *
    (n - spanCoord d0 (symStep d0 d1) (symStep d0 d2) (symStep d0 d3) 1) *
    (n - spanCoord d0 (symStep d0 d1) (symStep d0 d2) (symStep d0 d3) 2) *
    (n - spanCoord d0 (symStep d0 d1) (symStep d0 d2) (symStep d0 d3) 3) =
    (n - spanCoord 0 d1 d2 d3 0) *
    (n - spanCoord 0 d1 d2 d3 1) *
    (n - spanCoord 0 d1 d2 d3 2) *
    (n - spanCoord 0 d1 d2 d3 3) := by
  have hrel := relPos_sym d0 d1 d2 d3
  have hcoord : ∀ c : Fin 4,
      spanCoord d0 (symStep d0 d1) (symStep d0 d2) (symStep d0 d3) c =
        (-min5 (coordVec (symVec d0 (relPos 0 d1 d2 d3 0)) c)
               (coordVec (symVec d0 (relPos 0 d1 d2 d3 1)) c)
               (coordVec (symVec d0 (relPos 0 d1 d2 d3 2)) c)
               (coordVec (symVec d0 (relPos 0 d1 d2 d3 3)) c)
               (coordVec (symVec d0 (relPos 0 d1 d2 d3 4)) c)).toNat +
        (max5 (coordVec (symVec d0 (relPos 0 d1 d2 d3 0)) c)
              (coordVec (symVec d0 (relPos 0 d1 d2 d3 1)) c)
              (coordVec (symVec d0 (relPos 0 d1 d2 d3 2)) c)
              (coordVec (symVec d0 (relPos 0 d1 d2 d3 3)) c)
              (coordVec (symVec d0 (relPos 0 d1 d2 d3 4)) c)).toNat := by
    intro c
    simp only [spanCoord, loCoord, hiCoord, hrel]
  rw [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  fin_cases d0 <;>
    simp only [symVec, coordVec_0, coordVec_1, coordVec_2, coordVec_3, spanCoord, loCoord, hiCoord] <;>
    (try simp only [span_neg_eq]) <;> ring

private def sortedSpan3 (d1 d2 d3 : Fin 8) : ℕ × ℕ × ℕ × ℕ :=
  sort4 (spanCoord 0 d1 d2 d3 0) (spanCoord 0 d1 d2 d3 1)
        (spanCoord 0 d1 d2 d3 2) (spanCoord 0 d1 d2 d3 3)

private def classify3 (d1 d2 d3 : Fin 8) : ℕ :=
  if !validRel 0 d1 d2 d3 then 0
  else
    match sortedSpan3 d1 d2 d3 with
    | (4, 0, 0, 0) => 1
    | (3, 1, 0, 0) => 2
    | (2, 2, 0, 0) => 3
    | (2, 1, 1, 0) => 4
    | (2, 1, 0, 0) => 5
    | (1, 1, 1, 0) => 6
    | (1, 1, 1, 1) => 7
    | _ => 8

private def bucketVal (n : ℕ) : ℕ → ℕ
  | 1 => n * n * n * (n - 4)
  | 2 => n * n * (n - 1) * (n - 3)
  | 3 => n * n * (n - 2) * (n - 2)
  | 4 => n * (n - 1) * (n - 1) * (n - 2)
  | 5 => n * n * (n - 1) * (n - 2)
  | 6 => n * (n - 1) * (n - 1) * (n - 1)
  | 7 => (n - 1) * (n - 1) * (n - 1) * (n - 1)
  | _ => 0

set_option maxHeartbeats 800000 in
private lemma sortedSpan3_cases :
    ∀ d1 d2 d3 : Fin 8, validRel 0 d1 d2 d3 = true →
      sortedSpan3 d1 d2 d3 = (4, 0, 0, 0) ∨
      sortedSpan3 d1 d2 d3 = (3, 1, 0, 0) ∨
      sortedSpan3 d1 d2 d3 = (2, 2, 0, 0) ∨
      sortedSpan3 d1 d2 d3 = (2, 1, 1, 0) ∨
      sortedSpan3 d1 d2 d3 = (2, 1, 0, 0) ∨
      sortedSpan3 d1 d2 d3 = (1, 1, 1, 0) ∨
      sortedSpan3 d1 d2 d3 = (1, 1, 1, 1) := by
  decide

private lemma classify3_exhaustive :
    ∀ d1 d2 d3 : Fin 8, classify3 d1 d2 d3 ≠ 8 := by
  intro d1 d2 d3
  by_cases hv : validRel 0 d1 d2 d3 = true
  · rcases sortedSpan3_cases d1 d2 d3 hv with h | h | h | h | h | h | h <;>
      simp [classify3, hv, h]
  · simp [classify3, hv]

private lemma term_eq_bucketVal (n : ℕ) (d1 d2 d3 : Fin 8) :
    (if validRel 0 d1 d2 d3 = true then
      (n - spanCoord 0 d1 d2 d3 0) * (n - spanCoord 0 d1 d2 d3 1) *
      (n - spanCoord 0 d1 d2 d3 2) * (n - spanCoord 0 d1 d2 d3 3)
    else 0) = bucketVal n (classify3 d1 d2 d3) := by
  by_cases hv : validRel 0 d1 d2 d3 = true
  · rw [if_pos hv]
    have hsort := prod_sort4 n (spanCoord 0 d1 d2 d3 0) (spanCoord 0 d1 d2 d3 1)
      (spanCoord 0 d1 d2 d3 2) (spanCoord 0 d1 d2 d3 3)
    rw [← hsort]
    change (n - (sortedSpan3 d1 d2 d3).1) * (n - (sortedSpan3 d1 d2 d3).2.1) *
      (n - (sortedSpan3 d1 d2 d3).2.2.1) * (n - (sortedSpan3 d1 d2 d3).2.2.2) = _
    rcases sortedSpan3_cases d1 d2 d3 hv with h | h | h | h | h | h | h
    · rw [classify3]; simp [hv, h, bucketVal]; ring
    · rw [classify3]; simp [hv, h, bucketVal]; ring
    · rw [classify3]; simp [hv, h, bucketVal]; ring
    · rw [classify3]; simp [hv, h, bucketVal]; ring
    · rw [classify3]; simp [hv, h, bucketVal]; ring
    · rw [classify3]; simp [hv, h, bucketVal]; ring
    · rw [classify3]; simp [hv, h, bucketVal]
  · simp [hv, classify3, bucketVal]

private def countBucket (b : ℕ) : ℕ :=
  ((List.finRange 8).map fun d1 =>
    ((List.finRange 8).map fun d2 =>
      ((List.finRange 8).map fun d3 =>
        if classify3 d1 d2 d3 = b then 1 else 0).sum).sum).sum

set_option maxHeartbeats 800000 in
private lemma countBucket_1 : countBucket 1 = 1 := by decide
set_option maxHeartbeats 800000 in
private lemma countBucket_2 : countBucket 2 = 24 := by decide
set_option maxHeartbeats 800000 in
private lemma countBucket_3 : countBucket 3 = 18 := by decide
set_option maxHeartbeats 800000 in
private lemma countBucket_4 : countBucket 4 = 144 := by decide
set_option maxHeartbeats 800000 in
private lemma countBucket_5 : countBucket 5 = 30 := by decide
set_option maxHeartbeats 800000 in
private lemma countBucket_6 : countBucket 6 = 72 := by decide
set_option maxHeartbeats 800000 in
private lemma countBucket_7 : countBucket 7 = 48 := by decide

private lemma sum_fin8_eq_list (f : Fin 8 → ℕ) :
    (∑ d : Fin 8, f d) = ((List.finRange 8).map f).sum := by
  have h : (Finset.univ : Finset (Fin 8)) = (List.finRange 8).toFinset := by
    ext x
    simp [List.mem_finRange]
  rw [h, List.sum_toFinset _ (List.nodup_finRange 8)]

private lemma sum_triple_bucket (n : ℕ) :
    (∑ d1 : Fin 8, ∑ d2 : Fin 8, ∑ d3 : Fin 8, bucketVal n (classify3 d1 d2 d3)) =
      1 * bucketVal n 1 + 24 * bucketVal n 2 + 18 * bucketVal n 3 + 144 * bucketVal n 4 +
        30 * bucketVal n 5 + 72 * bucketVal n 6 + 48 * bucketVal n 7 := by
  have hsplit : ∀ d1 d2 d3 : Fin 8,
      bucketVal n (classify3 d1 d2 d3) =
        (if classify3 d1 d2 d3 = 1 then 1 else 0) * bucketVal n 1 +
        (if classify3 d1 d2 d3 = 2 then 1 else 0) * bucketVal n 2 +
        (if classify3 d1 d2 d3 = 3 then 1 else 0) * bucketVal n 3 +
        (if classify3 d1 d2 d3 = 4 then 1 else 0) * bucketVal n 4 +
        (if classify3 d1 d2 d3 = 5 then 1 else 0) * bucketVal n 5 +
        (if classify3 d1 d2 d3 = 6 then 1 else 0) * bucketVal n 6 +
        (if classify3 d1 d2 d3 = 7 then 1 else 0) * bucketVal n 7 := by
    intro d1 d2 d3
    have hne8 := classify3_exhaustive d1 d2 d3
    have hle : classify3 d1 d2 d3 ≤ 8 := by
      unfold classify3
      split_ifs
      · omega
      · split <;> omega
    interval_cases h : classify3 d1 d2 d3 <;> simp [bucketVal] at hne8 ⊢
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hcnt : ∀ b : ℕ,
      (∑ d1 : Fin 8, ∑ d2 : Fin 8, ∑ d3 : Fin 8, if classify3 d1 d2 d3 = b then 1 else 0) =
        countBucket b := by
    intro b
    unfold countBucket
    simp_rw [sum_fin8_eq_list]
  rw [hcnt 1, hcnt 2, hcnt 3, hcnt 4, hcnt 5, hcnt 6, hcnt 7,
      countBucket_1, countBucket_2, countBucket_3, countBucket_4,
      countBucket_5, countBucket_6, countBucket_7]

private lemma a_closed_form (n : ℕ) :
    a n = 8 * (
      1 * (n * n * n * (n - 4)) +
      24 * (n * n * (n - 1) * (n - 3)) +
      18 * (n * n * (n - 2) * (n - 2)) +
      144 * (n * (n - 1) * (n - 1) * (n - 2)) +
      30 * (n * n * (n - 1) * (n - 2)) +
      72 * (n * (n - 1) * (n - 1) * (n - 1)) +
      48 * ((n - 1) * (n - 1) * (n - 1) * (n - 1))) := by
  rw [a_eq_sum]
  simp_rw [Fintype.sum_prod_type]
  have hsym : ∀ d0 : Fin 8,
      (∑ d1 : Fin 8, ∑ d2 : Fin 8, ∑ d3 : Fin 8,
        if validRel d0 d1 d2 d3 = true then
          (n - spanCoord d0 d1 d2 d3 0) * (n - spanCoord d0 d1 d2 d3 1) *
          (n - spanCoord d0 d1 d2 d3 2) * (n - spanCoord d0 d1 d2 d3 3)
        else 0) =
      ∑ d1 : Fin 8, ∑ d2 : Fin 8, ∑ d3 : Fin 8, bucketVal n (classify3 d1 d2 d3) := by
    intro d0
    let e : Fin 8 ≃ Fin 8 := symStepEquiv d0
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun d3 _ => ?_
    have he : ∀ d : Fin 8, e d = symStep d0 d := fun _ => rfl
    simp_rw [he]
    rw [validRel_sym, prodSpan_sym, term_eq_bucketVal]
  simp_rw [hsym]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sum_triple_bucket]
  rfl

private lemma a_poly_ge_four (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 8 * (
      1 * ((n : ℤ) ^ 3 * ((n : ℤ) - 4)) +
      24 * ((n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((n : ℤ) - 3)) +
      18 * ((n : ℤ) ^ 2 * ((n : ℤ) - 2) ^ 2) +
      144 * ((n : ℤ) * ((n : ℤ) - 1) ^ 2 * ((n : ℤ) - 2)) +
      30 * ((n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((n : ℤ) - 2)) +
      72 * ((n : ℤ) * ((n : ℤ) - 1) ^ 3) +
      48 * ((n : ℤ) - 1) ^ 4) := by
  rw [a_closed_form n]
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub hn]
  ring

private lemma a_recurrence (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  rw [a_poly_ge_four n (by omega),
      a_poly_ge_four (n - 1) (by omega),
      a_poly_ge_four (n - 2) (by omega),
      a_poly_ge_four (n - 3) (by omega),
      a_poly_ge_four (n - 4) (by omega),
      a_poly_ge_four (n - 5) (by omega)]
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  have h5 : 5 ≤ n := by omega
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4, Nat.cast_sub h5]
  ring

private lemma a_val_0 : a 0 = 0 := by rw [a_closed_form]
private lemma a_val_1 : a 1 = 0 := by rw [a_closed_form]
private lemma a_val_2 : a 2 = 1536 := by rw [a_closed_form]
private lemma a_val_3 : a 3 = 39408 := by rw [a_closed_form]
private lemma a_val_4 : a 4 = 217728 := by rw [a_closed_form]
private lemma a_val_5 : a 5 = 702904 := by rw [a_closed_form]
private lemma a_val_6 : a 6 = 1726080 := by rw [a_closed_form]
private lemma a_val_7 : a 7 = 3583320 := by rw [a_closed_form]
private lemma a_val_8 : a 8 = 6635392 := by rw [a_closed_form]

private lemma coeff_natCast_mul (k n : ℕ) (f : PowerSeries ℚ) :
    coeff n ((k : PowerSeries ℚ) * f) = (k : ℚ) * coeff n f := by
  rw [← map_natCast C k, coeff_C_mul]

private lemma coeff_mul_one_sub_X_pow5 (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (f * (1 - X) ^ 5) =
      coeff n f
        - (if 1 ≤ n then 5 * coeff (n - 1) f else 0)
        + (if 2 ≤ n then 10 * coeff (n - 2) f else 0)
        - (if 3 ≤ n then 10 * coeff (n - 3) f else 0)
        + (if 4 ≤ n then 5 * coeff (n - 4) f else 0)
        - (if 5 ≤ n then coeff (n - 5) f else 0) := by
  have hexp : f * (1 - X) ^ 5 =
      f - 5 * (X * f) + 10 * (X ^ 2 * f) - 10 * (X ^ 3 * f) + 5 * (X ^ 4 * f) - X ^ 5 * f := by
    ring
  rw [hexp, map_sub, map_add, map_sub, map_add, map_sub,
    show (5 : PowerSeries ℚ) = ((5 : ℕ) : PowerSeries ℚ) from rfl,
    show (10 : PowerSeries ℚ) = ((10 : ℕ) : PowerSeries ℚ) from rfl,
    coeff_natCast_mul, coeff_natCast_mul, coeff_natCast_mul, coeff_natCast_mul]
  have hXk : ∀ (k : ℕ), coeff n (X ^ k * f) = if k ≤ n then coeff (n - k) f else 0 := by
    intro k
    rw [coeff_X_pow_mul']
  have hX1 : coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
    simpa using hXk 1
  rw [hX1, hXk 2, hXk 3, hXk 4, hXk 5]
  push_cast
  split_ifs <;> ring

private lemma coeff_rhs_poly (n : ℕ) :
    coeff n ((1536 : PowerSeries ℚ) * X ^ 2 + 31728 * X ^ 3 + 36048 * X ^ 4 -
        7016 * X ^ 5 + 2440 * X ^ 6 + 184 * X ^ 7 - 216 * X ^ 8) =
      (if n = 2 then (1536 : ℚ) else 0) +
      (if n = 3 then 31728 else 0) +
      (if n = 4 then 36048 else 0) -
      (if n = 5 then 7016 else 0) +
      (if n = 6 then 2440 else 0) +
      (if n = 7 then 184 else 0) -
      (if n = 8 then 216 else 0) := by
  rw [map_sub, map_add, map_add, map_sub, map_add, map_add,
    show (1536 : PowerSeries ℚ) = ((1536 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
    show (31728 : PowerSeries ℚ) = ((31728 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
    show (36048 : PowerSeries ℚ) = ((36048 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
    show (7016 : PowerSeries ℚ) = ((7016 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
    show (2440 : PowerSeries ℚ) = ((2440 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
    show (184 : PowerSeries ℚ) = ((184 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
    show (216 : PowerSeries ℚ) = ((216 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
    coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X_pow]
  push_cast
  split_ifs <;> ring

private lemma gf_eq :
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ)) * (1 - X) ^ 5 =
      8 * X ^ 2 * (192 + 3966 * X + 4506 * X ^ 2 - 877 * X ^ 3 + 305 * X ^ 4 + 23 * X ^ 5 -
        27 * X ^ 6) := by
  ext n
  rw [coeff_mul_one_sub_X_pow5]
  have hrhs :
      (8 : PowerSeries ℚ) * X ^ 2 *
          (192 + 3966 * X + 4506 * X ^ 2 - 877 * X ^ 3 + 305 * X ^ 4 + 23 * X ^ 5 - 27 * X ^ 6) =
        1536 * X ^ 2 + 31728 * X ^ 3 + 36048 * X ^ 4 - 7016 * X ^ 5 +
          2440 * X ^ 6 + 184 * X ^ 7 - 216 * X ^ 8 := by
    ring
  rw [hrhs, coeff_rhs_poly]
  by_cases hn9 : 9 ≤ n
  · have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    have h3 : 3 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have hne0 : n ≠ 0 := by omega
    have hne1 : n - 1 ≠ 0 := by omega
    have hne2 : n - 2 ≠ 0 := by omega
    have hne3 : n - 3 ≠ 0 := by omega
    have hne4 : n - 4 ≠ 0 := by omega
    have hne5 : n - 5 ≠ 0 := by omega
    have c2 : n ≠ 2 := by omega
    have c3 : n ≠ 3 := by omega
    have c4 : n ≠ 4 := by omega
    have c5 : n ≠ 5 := by omega
    have c6 : n ≠ 6 := by omega
    have c7 : n ≠ 7 := by omega
    have c8 : n ≠ 8 := by omega
    simp only [h1, h2, h3, h4, h5, ↓reduceIte, coeff_mk, hne0, hne1, hne2, hne3, hne4, hne5,
      c2, c3, c4, c5, c6, c7, c8]
    have hrec := a_recurrence n hn9
    have hrecQ : (a n : ℚ) = 5 * (a (n - 1) : ℚ) - 10 * (a (n - 2) : ℚ) +
        10 * (a (n - 3) : ℚ) - 5 * (a (n - 4) : ℚ) + (a (n - 5) : ℚ) := by
      exact_mod_cast hrec
    linarith
  · interval_cases n <;>
      simp [coeff_mk, a_val_0, a_val_1, a_val_2, a_val_3, a_val_4,
            a_val_5, a_val_6, a_val_7, a_val_8] <;>
      norm_num

end OMA.S_oeis_a188788_gf_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a188788_gf.main :=
  ⟨OMA.S_oeis_a188788_gf_Proof.gf_eq, OMA.S_oeis_a188788_gf_Proof.a_recurrence⟩
