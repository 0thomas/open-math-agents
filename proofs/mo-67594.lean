import OMAStatements.S_mo_67594

noncomputable section

open OMA.S_mo_67594 OMA.S_mo_67594.D

namespace Mo67594

private def A : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
private def Ai : ℂ := (3 / 5 : ℂ) - (4 / 5 : ℂ) * Complex.I
private def dVal : ℂ := (14 / 25 : ℂ)

private lemma hAAi : A * Ai = 1 := by
  apply Complex.ext <;> simp [A, Ai] <;> norm_num

private lemma hAiA : Ai * A = 1 := by
  rw [mul_comm]; exact hAAi

private lemma hstarA : star A = Ai := by
  apply Complex.ext <;> simp [A, Ai]

private lemma hstarAi : star Ai = A := by
  apply Complex.ext <;> simp [A, Ai]

private lemma hdVal : -A ^ 2 - Ai ^ 2 = dVal := by
  apply Complex.ext <;> simp [A, Ai, dVal, sq] <;> norm_num

private lemma hstarDVal : star dVal = dVal := by
  apply Complex.ext <;> simp [dVal]

private lemma hA_loop : A + Ai * dVal = -Ai ^ 3 := by
  have hd : dVal = -A ^ 2 - Ai ^ 2 := hdVal.symm
  rw [hd]
  calc A + Ai * (-A ^ 2 - Ai ^ 2)
      = A - (Ai * A) * A - Ai ^ 3 := by ring
    _ = A - 1 * A - Ai ^ 3 := by rw [hAiA]
    _ = -Ai ^ 3 := by ring

private lemma hAi_loop : Ai + A * dVal = -A ^ 3 := by
  have hd : dVal = -A ^ 2 - Ai ^ 2 := hdVal.symm
  rw [hd]
  calc Ai + A * (-A ^ 2 - Ai ^ 2)
      = Ai - A ^ 3 - (A * Ai) * Ai := by ring
    _ = Ai - A ^ 3 - 1 * Ai := by rw [hAAi]
    _ = -A ^ 3 := by ring

private lemma hCurlUnit : (-Ai ^ 3) * (-A ^ 3) = 1 := by
  calc (-Ai ^ 3) * (-A ^ 3) = (Ai * A) ^ 3 := by ring
    _ = 1 := by rw [hAiA]; ring

private lemma hCurlUnit_star : star (-Ai ^ 3) = -A ^ 3 := by
  simp [hstarAi]

private lemma hCurlA_star : star (-A ^ 3) = -Ai ^ 3 := by
  simp [hstarA]

private lemma hCurlA_inv : (-A ^ 3)⁻¹ = -Ai ^ 3 :=
  inv_eq_of_mul_eq_one_left hCurlUnit

private lemma hCurlA_mul_star (k : ℤ) :
    ((-A ^ 3) ^ k) * star ((-A ^ 3) ^ k) = 1 := by
  have h1 : star ((-A ^ 3) ^ k) = (star (-A ^ 3)) ^ k := map_zpow₀ (starRingEnd ℂ) _ k
  rw [h1, hCurlA_star, ← mul_zpow, mul_comm (-A ^ 3), hCurlUnit, one_zpow]

private lemma hCurlZpow_mul_star (k : ℤ) :
    ((-Ai ^ 3) ^ k) * star ((-Ai ^ 3) ^ k) = 1 := by
  have h1 : star ((-Ai ^ 3) ^ k) = (star (-Ai ^ 3)) ^ k := map_zpow₀ (starRingEnd ℂ) _ k
  rw [h1, hCurlUnit_star, ← mul_zpow, hCurlUnit, one_zpow]

private def cupW : Bool → Bool → ℂ
  | false, true => Complex.I * A
  | true, false => -Complex.I * Ai
  | _, _ => 0

private def posW (u0 u1 v0 v1 : Bool) : ℂ :=
  (if u0 = v0 ∧ u1 = v1 then A else 0) + Ai * cupW u0 u1 * cupW v0 v1

private def negW (u0 u1 v0 v1 : Bool) : ℂ :=
  (if u0 = v0 ∧ u1 = v1 then Ai else 0) + A * cupW u0 u1 * cupW v0 v1

private lemma star_cupW (a b : Bool) : star (cupW (!a) (!b)) = cupW a b := by
  cases a <;> cases b <;> simp [cupW, hstarA, hstarAi]

private lemma star_posW (u0 u1 v0 v1 : Bool) :
    star (posW (!u0) (!u1) (!v0) (!v1)) = negW v0 v1 u0 u1 := by
  cases u0 <;> cases u1 <;> cases v0 <;> cases v1 <;>
    simp [posW, negW, cupW, hstarA, hstarAi] <;> ring

private lemma star_negW (u0 u1 v0 v1 : Bool) :
    star (negW (!u0) (!u1) (!v0) (!v1)) = posW v0 v1 u0 u1 := by
  cases u0 <;> cases u1 <;> cases v0 <;> cases v1 <;>
    simp [posW, negW, cupW, hstarA, hstarAi] <;> ring

private lemma cupW_loop :
    ∑ b0 : Bool, ∑ b1 : Bool, cupW b0 b1 * cupW b0 b1 = dVal := by
  simp only [Fintype.sum_bool, cupW, mul_zero, add_zero, zero_add]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (-Complex.I * Ai) * (-Complex.I * Ai) + (Complex.I * A) * (Complex.I * A)
        = (Complex.I ^ 2) * (A ^ 2 + Ai ^ 2) := by ring
    _ = -A ^ 2 - Ai ^ 2 := by rw [hI]; ring
    _ = dVal := hdVal

private lemma cupW_snake (a c : Bool) :
    ∑ b : Bool, cupW a b * cupW b c = if a = c then 1 else 0 := by
  cases a <;> cases c <;> simp only [Fintype.sum_bool, cupW] <;>
    simp only [mul_zero, zero_mul, add_zero, zero_add]
  · simp only [↓reduceIte]
    calc (Complex.I * A) * (-Complex.I * Ai) = -(Complex.I ^ 2) * (A * Ai) := by ring
      _ = 1 := by rw [Complex.I_sq, hAAi]; ring
  · simp
  · simp
  · simp only [↓reduceIte]
    calc (-Complex.I * Ai) * (Complex.I * A) = -(Complex.I ^ 2) * (A * Ai) := by ring
      _ = 1 := by rw [Complex.I_sq, hAAi]; ring

private lemma cupW_snake' (a c : Bool) :
    ∑ b : Bool, cupW b a * cupW c b = if a = c then 1 else 0 := by
  cases a <;> cases c <;> simp only [Fintype.sum_bool, cupW] <;>
    simp only [mul_zero, zero_mul, add_zero, zero_add]
  · simp only [↓reduceIte]
    calc (-Complex.I * Ai) * (Complex.I * A) = -(Complex.I ^ 2) * (A * Ai) := by ring
      _ = 1 := by rw [Complex.I_sq, hAAi]; ring
  · simp
  · simp
  · simp only [↓reduceIte]
    calc (Complex.I * A) * (-Complex.I * Ai) = -(Complex.I ^ 2) * (A * Ai) := by ring
      _ = 1 := by rw [Complex.I_sq, hAAi]; ring

private def eval : {m n : ℕ} → D m n → (Fin m → Bool) → (Fin n → Bool) → ℂ
  | _, _, .id _ => fun u v => if u = v then 1 else 0
  | _, _, .cup n => fun u v => if ∀ i : Fin n, u i = v i.succ.succ then cupW (v 0) (v 1) else 0
  | _, _, .cap n => fun u v => if ∀ i : Fin n, u i.succ.succ = v i then cupW (u 0) (u 1) else 0
  | _, _, .pos n => fun u v => if ∀ i : Fin n, u i.succ.succ = v i.succ.succ then posW (u 0) (u 1) (v 0) (v 1) else 0
  | _, _, .neg n => fun u v => if ∀ i : Fin n, u i.succ.succ = v i.succ.succ then negW (u 0) (u 1) (v 0) (v 1) else 0
  | _, _, .sh a => let ea := eval a; fun u v => if u 0 = v 0 then ea (u ∘ Fin.succ) (v ∘ Fin.succ) else 0
  | _, _, .seq a b => let ea := eval a; let eb := eval b; fun u w => ∑ v, ea u v * eb v w

private lemma eval_id (n : ℕ) (u v : Fin n → Bool) :
    eval (.id n) u v = if u = v then 1 else 0 := rfl

private lemma eval_cup (n : ℕ) (u : Fin n → Bool) (v : Fin (n + 2) → Bool) :
    eval (.cup n) u v = if ∀ i : Fin n, u i = v i.succ.succ then cupW (v 0) (v 1) else 0 := rfl

private lemma eval_cap (n : ℕ) (u : Fin (n + 2) → Bool) (v : Fin n → Bool) :
    eval (.cap n) u v = if ∀ i : Fin n, u i.succ.succ = v i then cupW (u 0) (u 1) else 0 := rfl

private lemma eval_pos (n : ℕ) (u v : Fin (n + 2) → Bool) :
    eval (.pos n) u v = if ∀ i : Fin n, u i.succ.succ = v i.succ.succ then posW (u 0) (u 1) (v 0) (v 1) else 0 := rfl

private lemma eval_neg (n : ℕ) (u v : Fin (n + 2) → Bool) :
    eval (.neg n) u v = if ∀ i : Fin n, u i.succ.succ = v i.succ.succ then negW (u 0) (u 1) (v 0) (v 1) else 0 := rfl

private lemma eval_sh {m n : ℕ} (a : D m n) (u : Fin (m + 1) → Bool) (v : Fin (n + 1) → Bool) :
    eval (.sh a) u v = if u 0 = v 0 then eval a (u ∘ Fin.succ) (v ∘ Fin.succ) else 0 := rfl

private lemma eval_seq {l m n : ℕ} (a : D l m) (b : D m n) (u : Fin l → Bool) (w : Fin n → Bool) :
    eval (.seq a b) u w = ∑ v, eval a u v * eval b v w := rfl

private lemma eval_seq_left {l m n : ℕ} {a a' : D l m} (b : D m n)
    (h : ∀ u v, eval a u v = eval a' u v) (u : Fin l → Bool) (w : Fin n → Bool) :
    eval (.seq a b) u w = eval (.seq a' b) u w := by
  rw [eval_seq, eval_seq]; exact Finset.sum_congr rfl fun v _ => by rw [h]

private lemma eval_seq_right {l m n : ℕ} (a : D l m) {b b' : D m n}
    (h : ∀ u v, eval b u v = eval b' u v) (u : Fin l → Bool) (w : Fin n → Bool) :
    eval (.seq a b) u w = eval (.seq a b') u w := by
  rw [eval_seq, eval_seq]; exact Finset.sum_congr rfl fun v _ => by rw [h]

private lemma eval_sh_congr {m n : ℕ} {a a' : D m n}
    (h : ∀ u v, eval a u v = eval a' u v) (u : Fin (m + 1) → Bool) (v : Fin (n + 1) → Bool) :
    eval (.sh a) u v = eval (.sh a') u v := by
  rw [eval_sh, eval_sh]; split_ifs <;> simp [h]

private def flip {n : ℕ} (u : Fin n → Bool) : Fin n → Bool := fun i => !(u i)

private lemma flip_invol {n : ℕ} (u : Fin n → Bool) : flip (flip u) = u := by
  funext i; simp [flip]

private lemma flip_inj {n : ℕ} {u v : Fin n → Bool} : flip u = flip v ↔ u = v := by
  constructor
  · intro h; funext i; have := congrFun h i; simpa [flip] using this
  · intro h; rw [h]

private lemma eval_mirror : ∀ {m n : ℕ} (a : D m n) (u : Fin m → Bool) (v : Fin n → Bool),
    eval (mirror a) v u = star (eval a (flip u) (flip v))
  | _, _, .id _, u, v => by
    simp only [mirror, eval_id]
    by_cases h : v = u
    · subst h; simp [flip]
    · have h1 : flip u ≠ flip v := fun hc => h (flip_inj.mp hc).symm
      simp [h, h1]
  | _, _, .cup n, u, v => by
    simp only [mirror, eval_cap, eval_cup]
    have hiff : (∀ i : Fin n, v i.succ.succ = u i) ↔ (∀ i : Fin n, flip u i = flip v i.succ.succ) := by
      constructor
      · intro h i; simp [flip, h i]
      · intro h i; have := h i; simp [flip] at this; exact this.symm
    by_cases h : ∀ i : Fin n, v i.succ.succ = u i
    · simp only [if_pos h, if_pos (hiff.mp h)]
      exact (star_cupW (v 0) (v 1)).symm
    · simp only [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), star_zero]
  | _, _, .cap n, u, v => by
    simp only [mirror, eval_cup, eval_cap]
    have hiff : (∀ i : Fin n, v i = u i.succ.succ) ↔ (∀ i : Fin n, flip u i.succ.succ = flip v i) := by
      constructor
      · intro h i; simp [flip, h i]
      · intro h i; have := h i; simp [flip] at this; exact this.symm
    by_cases h : ∀ i : Fin n, v i = u i.succ.succ
    · simp only [if_pos h, if_pos (hiff.mp h)]
      exact (star_cupW (u 0) (u 1)).symm
    · simp only [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), star_zero]
  | _, _, .pos n, u, v => by
    simp only [mirror, eval_neg, eval_pos]
    have hiff : (∀ i : Fin n, v i.succ.succ = u i.succ.succ) ↔
        (∀ i : Fin n, flip u i.succ.succ = flip v i.succ.succ) := by
      constructor
      · intro h i; simp [flip, h i]
      · intro h i; have := h i; simp [flip] at this; exact this.symm
    by_cases h : ∀ i : Fin n, v i.succ.succ = u i.succ.succ
    · simp only [if_pos h, if_pos (hiff.mp h)]
      exact (star_posW (u 0) (u 1) (v 0) (v 1)).symm
    · simp only [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), star_zero]
  | _, _, .neg n, u, v => by
    simp only [mirror, eval_pos, eval_neg]
    have hiff : (∀ i : Fin n, v i.succ.succ = u i.succ.succ) ↔
        (∀ i : Fin n, flip u i.succ.succ = flip v i.succ.succ) := by
      constructor
      · intro h i; simp [flip, h i]
      · intro h i; have := h i; simp [flip] at this; exact this.symm
    by_cases h : ∀ i : Fin n, v i.succ.succ = u i.succ.succ
    · simp only [if_pos h, if_pos (hiff.mp h)]
      exact (star_negW (u 0) (u 1) (v 0) (v 1)).symm
    · simp only [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), star_zero]
  | _, _, .sh a, u, v => by
    simp only [mirror, eval_sh]
    have hiff : v 0 = u 0 ↔ flip u 0 = flip v 0 := by simp [flip, eq_comm]
    by_cases h : v 0 = u 0
    · simp only [if_pos h, if_pos (hiff.mp h)]
      exact eval_mirror a (u ∘ Fin.succ) (v ∘ Fin.succ)
    · simp only [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), star_zero]
  | _, _, .seq (n := k) a b, u, w => by
    simp only [mirror, eval_seq, star_sum, star_mul]
    let eFlip : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := flip, invFun := flip, left_inv := flip_invol, right_inv := flip_invol }
    rw [← Equiv.sum_comp eFlip]
    refine Finset.sum_congr rfl fun v _ => ?_
    change eval (mirror b) w (flip v) * eval (mirror a) (flip v) u =
      star (eval b v (flip w)) * star (eval a (flip u) v)
    rw [eval_mirror b (flip v) w, eval_mirror a u (flip v), flip_invol]

private def cons1 {n : ℕ} : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
  Fin.consEquiv (fun _ => Bool)

private def cons2 {n : ℕ} : (Bool × Bool × (Fin n → Bool)) ≃ (Fin (n + 2) → Bool) :=
  (Equiv.prodCongr (Equiv.refl Bool) cons1).trans cons1

private def cons3 {n : ℕ} : (Bool × Bool × Bool × (Fin n → Bool)) ≃ (Fin (n + 3) → Bool) :=
  (Equiv.prodCongr (Equiv.refl Bool) cons2).trans cons1

private lemma cons1_zero {n : ℕ} (b : Bool) (t : Fin n → Bool) : cons1 (b, t) 0 = b := rfl
private lemma cons1_succ {n : ℕ} (b : Bool) (t : Fin n → Bool) : (cons1 (b, t)) ∘ Fin.succ = t := by funext i; rfl
private lemma cons2_zero {n : ℕ} (b0 b1 : Bool) (t : Fin n → Bool) : cons2 (b0, b1, t) 0 = b0 := rfl
private lemma cons2_one {n : ℕ} (b0 b1 : Bool) (t : Fin n → Bool) : cons2 (b0, b1, t) 1 = b1 := rfl
private lemma cons2_tail {n : ℕ} (b0 b1 : Bool) (t : Fin n → Bool) (i : Fin n) : cons2 (b0, b1, t) i.succ.succ = t i := rfl
private lemma cons2_succ {n : ℕ} (b0 b1 : Bool) (t : Fin n → Bool) : (cons2 (b0, b1, t)) ∘ Fin.succ = cons1 (b1, t) := by funext i; rfl

private lemma fun_eq_cons1 {n : ℕ} (u : Fin (n + 1) → Bool) :
    u = cons1 (u 0, u ∘ Fin.succ) := by
  funext i; refine Fin.cases rfl (fun j => rfl) i

private lemma fun_eq_cons2 {n : ℕ} (u : Fin (n + 2) → Bool) :
    u = cons2 (u 0, u 1, fun i => u i.succ.succ) := by
  funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i

private lemma eval_assoc {l m n k : ℕ} (a : D l m) (b : D m n) (c : D n k)
    (u : Fin l → Bool) (w : Fin k → Bool) :
    eval (.seq (.seq a b) c) u w = eval (.seq a (.seq b c)) u w := by
  simp only [eval_seq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => mul_assoc _ _ _

private lemma eval_leftId {m n : ℕ} (a : D m n) (u : Fin m → Bool) (v : Fin n → Bool) :
    eval (.seq (.id m) a) u v = eval a u v := by
  simp only [eval_seq, eval_id, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma eval_rightId {m n : ℕ} (a : D m n) (u : Fin m → Bool) (v : Fin n → Bool) :
    eval (.seq a (.id n)) u v = eval a u v := by
  simp only [eval_seq, eval_id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma eval_shId (n : ℕ) (u v : Fin (n + 1) → Bool) :
    eval (.sh (.id n)) u v = eval (.id (n + 1)) u v := by
  simp only [eval_sh, eval_id]
  by_cases h0 : u 0 = v 0
  · rw [if_pos h0]
    have heq : (u ∘ Fin.succ = v ∘ Fin.succ) ↔ (u = v) :=
      ⟨fun h => by rw [fun_eq_cons1 u, fun_eq_cons1 v, h0, h], fun h => by rw [h]⟩
    by_cases h1 : u = v
    · rw [if_pos (heq.mpr h1), if_pos h1]
    · rw [if_neg (fun hc => h1 (heq.mp hc)), if_neg h1]
  · have hne : u ≠ v := fun hc => h0 (by rw [hc])
    rw [if_neg h0, if_neg hne]

private lemma eval_shSeq {l m n : ℕ} (a : D l m) (b : D m n)
    (u : Fin (l + 1) → Bool) (w : Fin (n + 1) → Bool) :
    eval (.sh (.seq a b)) u w = eval (.seq (.sh a) (.sh b)) u w := by
  simp only [eval_sh, eval_seq]
  rw [← Equiv.sum_comp cons1, Fintype.sum_prod_type]
  have h1 : ∀ b0 : Bool, ∀ t : Fin m → Bool,
      (if u 0 = cons1 (b0, t) 0 then eval a (u ∘ Fin.succ) (cons1 (b0, t) ∘ Fin.succ) else 0) *
      (if cons1 (b0, t) 0 = w 0 then eval b (cons1 (b0, t) ∘ Fin.succ) (w ∘ Fin.succ) else 0) =
      (if b0 = u 0 then 1 else 0) * (if u 0 = w 0 then eval a (u ∘ Fin.succ) t * eval b t (w ∘ Fin.succ) else 0) := by
    intro b0 t
    rw [cons1_zero, cons1_succ]
    by_cases hb0 : b0 = u 0 <;> by_cases huw : u 0 = w 0
    · subst hb0; simp [huw]
    · subst hb0; simp [huw]
    · simp [hb0, eq_comm]
    · simp [hb0, eq_comm]
  simp only [h1, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
  by_cases huw : u 0 = w 0 <;> simp [huw]

private lemma eval_pos_decomp (n : ℕ) (u v : Fin (n + 2) → Bool) :
    eval (.pos n) u v = A * eval (.id (n + 2)) u v + Ai * eval (.seq (.cap n) (.cup n)) u v := by
  simp only [eval_pos, eval_id, eval_seq, eval_cap, eval_cup, posW]
  have hcapcup : (∑ t : Fin n → Bool,
      (if ∀ i : Fin n, u i.succ.succ = t i then cupW (u 0) (u 1) else 0) *
      (if ∀ i : Fin n, t i = v i.succ.succ then cupW (v 0) (v 1) else 0)) =
      if ∀ i : Fin n, u i.succ.succ = v i.succ.succ then cupW (u 0) (u 1) * cupW (v 0) (v 1) else 0 := by
    have h1 : ∀ t : Fin n → Bool, (∀ i : Fin n, u i.succ.succ = t i) ↔ t = fun i => u i.succ.succ :=
      fun t => ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [h]⟩
    simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ((fun i : Fin n => v i.succ.succ) = fun i : Fin n => u i.succ.succ) ↔
        (∀ i : Fin n, u i.succ.succ = v i.succ.succ) :=
      ⟨fun h i => (congrFun h i).symm, fun h => funext fun i => (h i).symm⟩
    simp only [h2]
    by_cases htail : ∀ i : Fin n, u i.succ.succ = v i.succ.succ
    · rw [if_pos htail, if_pos htail]
    · rw [if_neg htail, if_neg htail, mul_zero]
  rw [hcapcup]
  by_cases htail : ∀ i : Fin n, u i.succ.succ = v i.succ.succ
  · rw [if_pos htail, if_pos htail]
    have heq : (u = v) ↔ (u 0 = v 0 ∧ u 1 = v 1) :=
      ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => by
        rw [fun_eq_cons2 u, fun_eq_cons2 v, h0, h1]
        congr 1; congr 1; congr 1; funext i; exact htail i⟩
    by_cases h01 : u 0 = v 0 ∧ u 1 = v 1
    · rw [if_pos h01, if_pos (heq.mpr h01)]; ring
    · rw [if_neg h01, if_neg (fun hc => h01 (heq.mp hc))]; ring
  · have hne : u ≠ v := fun hc => htail (fun i => by rw [hc])
    rw [if_neg htail, if_neg htail, if_neg hne]; ring

private lemma eval_neg_decomp (n : ℕ) (u v : Fin (n + 2) → Bool) :
    eval (.neg n) u v = Ai * eval (.id (n + 2)) u v + A * eval (.seq (.cap n) (.cup n)) u v := by
  simp only [eval_neg, eval_id, eval_seq, eval_cap, eval_cup, negW]
  have hcapcup : (∑ t : Fin n → Bool,
      (if ∀ i : Fin n, u i.succ.succ = t i then cupW (u 0) (u 1) else 0) *
      (if ∀ i : Fin n, t i = v i.succ.succ then cupW (v 0) (v 1) else 0)) =
      if ∀ i : Fin n, u i.succ.succ = v i.succ.succ then cupW (u 0) (u 1) * cupW (v 0) (v 1) else 0 := by
    have h1 : ∀ t : Fin n → Bool, (∀ i : Fin n, u i.succ.succ = t i) ↔ t = fun i => u i.succ.succ :=
      fun t => ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [h]⟩
    simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ((fun i : Fin n => v i.succ.succ) = fun i : Fin n => u i.succ.succ) ↔
        (∀ i : Fin n, u i.succ.succ = v i.succ.succ) :=
      ⟨fun h i => (congrFun h i).symm, fun h => funext fun i => (h i).symm⟩
    simp only [h2]
    by_cases htail : ∀ i : Fin n, u i.succ.succ = v i.succ.succ
    · rw [if_pos htail, if_pos htail]
    · rw [if_neg htail, if_neg htail, mul_zero]
  rw [hcapcup]
  by_cases htail : ∀ i : Fin n, u i.succ.succ = v i.succ.succ
  · rw [if_pos htail, if_pos htail]
    have heq : (u = v) ↔ (u 0 = v 0 ∧ u 1 = v 1) :=
      ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => by
        rw [fun_eq_cons2 u, fun_eq_cons2 v, h0, h1]
        congr 1; congr 1; congr 1; funext i; exact htail i⟩
    by_cases h01 : u 0 = v 0 ∧ u 1 = v 1
    · rw [if_pos h01, if_pos (heq.mpr h01)]; ring
    · rw [if_neg h01, if_neg (fun hc => h01 (heq.mp hc))]; ring
  · have hne : u ≠ v := fun hc => htail (fun i => by rw [hc])
    rw [if_neg htail, if_neg htail, if_neg hne]; ring

private lemma eval_sh_pos_decomp (n : ℕ) (u v : Fin (n + 3) → Bool) :
    eval (.sh (.pos n)) u v =
      A * eval (.id (n + 3)) u v + Ai * eval (.sh (.seq (.cap n) (.cup n))) u v := by
  rw [eval_sh, eval_sh]
  by_cases h0 : u 0 = v 0
  · rw [if_pos h0, if_pos h0, eval_pos_decomp]
    have hsh := eval_shId (n + 2) u v
    rw [eval_sh, if_pos h0] at hsh
    rw [hsh]
  · have hne : u ≠ v := fun hc => h0 (by rw [hc])
    rw [if_neg h0, if_neg h0, eval_id, if_neg hne]; ring

private lemma eval_sh_neg_decomp (n : ℕ) (u v : Fin (n + 3) → Bool) :
    eval (.sh (.neg n)) u v =
      Ai * eval (.id (n + 3)) u v + A * eval (.sh (.seq (.cap n) (.cup n))) u v := by
  rw [eval_sh, eval_sh]
  by_cases h0 : u 0 = v 0
  · rw [if_pos h0, if_pos h0, eval_neg_decomp]
    have hsh := eval_shId (n + 2) u v
    rw [eval_sh, if_pos h0] at hsh
    rw [hsh]
  · have hne : u ≠ v := fun hc => h0 (by rw [hc])
    rw [if_neg h0, if_neg h0, eval_id, if_neg hne]; ring

private lemma eval_cup_cap_loop (n : ℕ) (u v : Fin n → Bool) :
    eval (.seq (.cup n) (.cap n)) u v = dVal * eval (.id n) u v := by
  rw [eval_seq, ← Equiv.sum_comp cons2]
  simp only [Fintype.sum_prod_type, eval_cup, eval_cap]
  have hsimp : ∀ b0 b1 : Bool, ∀ t : Fin n → Bool,
      (if ∀ i : Fin n, u i = cons2 (b0, b1, t) i.succ.succ then cupW (cons2 (b0, b1, t) 0) (cons2 (b0, b1, t) 1) else 0) *
      (if ∀ i : Fin n, cons2 (b0, b1, t) i.succ.succ = v i then cupW (cons2 (b0, b1, t) 0) (cons2 (b0, b1, t) 1) else 0) =
      (if t = u then 1 else 0) * (if u = v then cupW b0 b1 * cupW b0 b1 else 0) := by
    intro b0 b1 t
    have htu : (∀ i : Fin n, u i = cons2 (b0, b1, t) i.succ.succ) ↔ t = u :=
      ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [cons2_tail, h]⟩
    have htv : (∀ i : Fin n, cons2 (b0, b1, t) i.succ.succ = v i) ↔ t = v :=
      ⟨fun h => funext h, fun h i => by rw [cons2_tail, h]⟩
    simp only [htu, htv, cons2_zero, cons2_one]
    by_cases h1 : t = u <;> by_cases h2 : u = v
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · simp [h1]
    · simp [h1]
  simp only [hsimp, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
  rw [eval_id]
  by_cases huv : u = v
  · simp only [if_pos huv, mul_one, cupW_loop]
  · simp only [if_neg huv, Finset.sum_const_zero, mul_zero]

private lemma eval_snake (n : ℕ) (u v : Fin (n + 1) → Bool) :
    eval (.seq (.cup (n + 1)) (.sh (.cap n))) u v = eval (.id (n + 1)) u v := by
  rw [eval_seq, ← Equiv.sum_comp cons3]
  simp only [Fintype.sum_prod_type, eval_cup, eval_sh, eval_cap]
  have hstep : ∀ b0 b1 b2 : Bool, ∀ t : Fin n → Bool,
      (if ∀ i : Fin (n + 1), u i = cons3 (b0, b1, b2, t) i.succ.succ then
          cupW (cons3 (b0, b1, b2, t) 0) (cons3 (b0, b1, b2, t) 1) else 0) *
      (if cons3 (b0, b1, b2, t) 0 = v 0 then
          if ∀ i : Fin n, (cons3 (b0, b1, b2, t) ∘ Fin.succ) i.succ.succ = (v ∘ Fin.succ) i then
            cupW ((cons3 (b0, b1, b2, t) ∘ Fin.succ) 0) ((cons3 (b0, b1, b2, t) ∘ Fin.succ) 1) else 0 else 0) =
      (if b0 = v 0 then 1 else 0) * (if b2 = u 0 then 1 else 0) *
        (if t = u ∘ Fin.succ then 1 else 0) *
        (if u ∘ Fin.succ = v ∘ Fin.succ then cupW (v 0) b1 * cupW b1 (u 0) else 0) := by
    intro b0 b1 b2 t
    have h1 : (∀ i : Fin (n + 1), u i = cons3 (b0, b1, b2, t) i.succ.succ) ↔ (b2 = u 0 ∧ t = u ∘ Fin.succ) :=
      ⟨fun h => ⟨(h 0).symm, funext fun i => (h i.succ).symm⟩,
       fun ⟨h2, ht⟩ i => Fin.cases h2.symm (fun j => (congrFun ht j).symm) i⟩
    have h2 : (∀ i : Fin n, (cons3 (b0, b1, b2, t) ∘ Fin.succ) i.succ.succ = (v ∘ Fin.succ) i) ↔
        t = v ∘ Fin.succ := ⟨fun h => funext h, fun h i => congrFun h i⟩
    simp only [h1, h2]
    change (if b2 = u 0 ∧ t = u ∘ Fin.succ then cupW b0 b1 else 0) *
      (if b0 = v 0 then if t = v ∘ Fin.succ then cupW b1 b2 else 0 else 0) = _
    by_cases hb0 : b0 = v 0
    · subst hb0
      by_cases hb2 : b2 = u 0
      · subst hb2
        by_cases ht : t = u ∘ Fin.succ
        · subst ht
          by_cases huv : u ∘ Fin.succ = v ∘ Fin.succ <;> simp [huv]
        · simp [ht]
      · simp [hb2]
    · simp [hb0]
  simp only [hstep, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, one_mul, mul_one]
  rw [eval_id]
  by_cases huv : u ∘ Fin.succ = v ∘ Fin.succ
  · simp only [if_pos huv, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, cupW_snake]
    by_cases h0 : v 0 = u 0
    · have heq : u = v := by rw [fun_eq_cons1 u, fun_eq_cons1 v, h0, huv]
      simp [h0, heq]
    · have hne : u ≠ v := fun hc => h0 (by rw [hc])
      simp [h0, hne]
  · have hne : u ≠ v := fun hc => huv (by rw [hc])
    simp [huv, hne]

private lemma eval_snake' (n : ℕ) (u v : Fin (n + 1) → Bool) :
    eval (.seq (.sh (.cup n)) (.cap (n + 1))) u v = eval (.id (n + 1)) u v := by
  have hstar : star (eval (.seq (.sh (.cup n)) (.cap (n + 1))) (flip (flip u)) (flip (flip v))) =
      star (eval (.id (n + 1)) (flip (flip u)) (flip (flip v))) := by
    rw [← eval_mirror, ← eval_mirror]
    exact eval_snake n (flip v) (flip u)
  rw [flip_invol, flip_invol] at hstar
  exact star_injective hstar

private lemma eval_disCup {m n : ℕ} (a : D m n) (u : Fin m → Bool) (w : Fin (n + 2) → Bool) :
    eval (.seq (.cup m) (.sh (.sh a))) u w = eval (.seq a (.cup n)) u w := by
  rw [eval_seq, eval_seq, ← Equiv.sum_comp cons2]
  simp only [Fintype.sum_prod_type, eval_cup, eval_sh]
  have hL : ∀ b0 b1 : Bool, ∀ t : Fin m → Bool,
      (if ∀ i : Fin m, u i = cons2 (b0, b1, t) i.succ.succ then
          cupW (cons2 (b0, b1, t) 0) (cons2 (b0, b1, t) 1) else 0) *
      (if cons2 (b0, b1, t) 0 = w 0 then
          if (cons2 (b0, b1, t) ∘ Fin.succ) 0 = (w ∘ Fin.succ) 0 then
            eval a ((cons2 (b0, b1, t) ∘ Fin.succ) ∘ Fin.succ) ((w ∘ Fin.succ) ∘ Fin.succ) else 0 else 0) =
      (if b0 = w 0 then 1 else 0) * (if b1 = w 1 then 1 else 0) * (if t = u then 1 else 0) *
        (cupW (w 0) (w 1) * eval a u (fun i => w i.succ.succ)) := by
    intro b0 b1 t
    have ht : (∀ i : Fin m, u i = cons2 (b0, b1, t) i.succ.succ) ↔ t = u :=
      ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [cons2_tail, h]⟩
    simp only [ht]
    change (if t = u then cupW b0 b1 else 0) *
      (if b0 = w 0 then if b1 = w 1 then eval a t (fun i => w i.succ.succ) else 0 else 0) = _
    by_cases h0 : b0 = w 0
    · subst h0
      by_cases h1 : b1 = w 1
      · subst h1
        by_cases h2 : t = u
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    · simp [h0]
  simp only [hL, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, one_mul, mul_one]
  have h1 : ∀ v : Fin n → Bool, (∀ i : Fin n, v i = w i.succ.succ) ↔ v = fun i => w i.succ.succ :=
    fun v => ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma eval_disCap {m n : ℕ} (a : D m n) (u : Fin (m + 2) → Bool) (w : Fin n → Bool) :
    eval (.seq (.sh (.sh a)) (.cap n)) u w = eval (.seq (.cap m) a) u w := by
  have hstar : star (eval (.seq (.sh (.sh a)) (.cap n)) (flip (flip u)) (flip (flip w))) =
      star (eval (.seq (.cap m) a) (flip (flip u)) (flip (flip w))) := by
    rw [← eval_mirror, ← eval_mirror]
    exact eval_disCup (mirror a) (flip w) (flip u)
  rw [flip_invol, flip_invol] at hstar
  exact star_injective hstar

private lemma eval_disPos {m n : ℕ} (a : D m n) (u : Fin (m + 2) → Bool) (w : Fin (n + 2) → Bool) :
    eval (.seq (.pos m) (.sh (.sh a))) u w = eval (.seq (.sh (.sh a)) (.pos n)) u w := by
  rw [eval_seq, eval_seq]
  simp only [eval_pos_decomp, add_mul, mul_add, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmul : ∀ (c : ℂ) (f g : (Fin (n + 2) → Bool) → ℂ),
      (∑ v, f v * (c * g v)) = c * ∑ v, f v * g v := by
    intro c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [hmul, hmul]
  have h1 : eval (.seq (.id (m + 2)) (.sh (.sh a))) u w = eval (.seq (.sh (.sh a)) (.id (n + 2))) u w := by
    rw [eval_leftId, eval_rightId]
  have h2 : eval (.seq (.seq (.cap m) (.cup m)) (.sh (.sh a))) u w =
      eval (.seq (.sh (.sh a)) (.seq (.cap n) (.cup n))) u w := by
    calc eval (.seq (.seq (.cap m) (.cup m)) (.sh (.sh a))) u w
        = eval (.seq (.cap m) (.seq (.cup m) (.sh (.sh a)))) u w := eval_assoc _ _ _ u w
      _ = eval (.seq (.cap m) (.seq a (.cup n))) u w := eval_seq_right _ (eval_disCup a) u w
      _ = eval (.seq (.seq (.cap m) a) (.cup n)) u w := (eval_assoc _ _ _ u w).symm
      _ = eval (.seq (.seq (.sh (.sh a)) (.cap n)) (.cup n)) u w :=
          eval_seq_left _ (fun x y => (eval_disCap a x y).symm) u w
      _ = eval (.seq (.sh (.sh a)) (.seq (.cap n) (.cup n))) u w := eval_assoc _ _ _ u w
  rw [eval_seq, eval_seq] at h1 h2
  rw [h1, h2]

private lemma eval_disNeg {m n : ℕ} (a : D m n) (u : Fin (m + 2) → Bool) (w : Fin (n + 2) → Bool) :
    eval (.seq (.neg m) (.sh (.sh a))) u w = eval (.seq (.sh (.sh a)) (.neg n)) u w := by
  have hstar : star (eval (.seq (.neg m) (.sh (.sh a))) (flip (flip u)) (flip (flip w))) =
      star (eval (.seq (.sh (.sh a)) (.neg n)) (flip (flip u)) (flip (flip w))) := by
    rw [← eval_mirror, ← eval_mirror]
    exact (eval_disPos (mirror a) (flip w) (flip u)).symm
  rw [flip_invol, flip_invol] at hstar
  exact star_injective hstar

private lemma eval_cup_sh_e (n : ℕ) (u : Fin (n + 1) → Bool) (w : Fin (n + 3) → Bool) :
    eval (.seq (.cup (n + 1)) (.sh (.seq (.cap n) (.cup n)))) u w = eval (.sh (.cup n)) u w := by
  calc eval (.seq (.cup (n + 1)) (.sh (.seq (.cap n) (.cup n)))) u w
      = eval (.seq (.cup (n + 1)) (.seq (.sh (.cap n)) (.sh (.cup n)))) u w :=
        eval_seq_right _ (eval_shSeq (.cap n) (.cup n)) u w
    _ = eval (.seq (.seq (.cup (n + 1)) (.sh (.cap n))) (.sh (.cup n))) u w := (eval_assoc _ _ _ u w).symm
    _ = eval (.seq (.id (n + 1)) (.sh (.cup n))) u w := eval_seq_left _ (eval_snake n) u w
    _ = eval (.sh (.cup n)) u w := eval_leftId _ u w

private lemma eval_shCup_e (n : ℕ) (u : Fin (n + 1) → Bool) (w : Fin (n + 3) → Bool) :
    eval (.seq (.sh (.cup n)) (.seq (.cap (n + 1)) (.cup (n + 1)))) u w = eval (.cup (n + 1)) u w := by
  calc eval (.seq (.sh (.cup n)) (.seq (.cap (n + 1)) (.cup (n + 1)))) u w
      = eval (.seq (.seq (.sh (.cup n)) (.cap (n + 1))) (.cup (n + 1))) u w := (eval_assoc _ _ _ u w).symm
    _ = eval (.seq (.id (n + 1)) (.cup (n + 1))) u w := eval_seq_left _ (eval_snake' n) u w
    _ = eval (.cup (n + 1)) u w := eval_leftId _ u w

private lemma eval_e_sq (n : ℕ) (u w : Fin (n + 2) → Bool) :
    eval (.seq (.seq (.cap n) (.cup n)) (.seq (.cap n) (.cup n))) u w =
      dVal * eval (.seq (.cap n) (.cup n)) u w := by
  calc eval (.seq (.seq (.cap n) (.cup n)) (.seq (.cap n) (.cup n))) u w
      = eval (.seq (.cap n) (.seq (.cup n) (.seq (.cap n) (.cup n)))) u w := eval_assoc _ _ _ u w
    _ = eval (.seq (.cap n) (.seq (.seq (.cup n) (.cap n)) (.cup n))) u w :=
        eval_seq_right _ (fun x y => (eval_assoc _ _ _ x y).symm) u w
    _ = ∑ v, eval (.cap n) u v * (∑ t, (dVal * eval (.id n) v t) * eval (.cup n) t w) := by
        rw [eval_seq]; refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        rw [eval_seq]; refine Finset.sum_congr rfl fun t _ => by rw [eval_cup_cap_loop]
    _ = dVal * eval (.seq (.cap n) (.cup n)) u w := by
        simp only [mul_assoc, ← Finset.mul_sum]
        have h5 : ∀ v, (∑ t, eval (.id n) v t * eval (.cup n) t w) = eval (.cup n) v w :=
          fun v => by rw [← eval_seq]; exact eval_leftId _ v w
        simp only [h5, eval_seq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring

private lemma eval_bend (n : ℕ) (u : Fin (n + 1) → Bool) (w : Fin (n + 3) → Bool) :
    eval (.seq (.cup (n + 1)) (.sh (.pos n))) u w =
    eval (.seq (.sh (.cup n)) (.neg (n + 1))) u w := by
  have hmul : ∀ (c : ℂ) (f g : (Fin (n + 3) → Bool) → ℂ),
      (∑ v, f v * (c * g v)) = c * ∑ v, f v * g v := by
    intro c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [eval_seq, eval_seq]
  simp only [eval_sh_pos_decomp, eval_neg_decomp, mul_add, Finset.sum_add_distrib, hmul]
  simp only [← eval_seq, eval_rightId, eval_cup_sh_e, eval_shCup_e]
  ring

private lemma eval_bend' (n : ℕ) (u : Fin (n + 1) → Bool) (w : Fin (n + 3) → Bool) :
    eval (.seq (.cup (n + 1)) (.sh (.neg n))) u w =
    eval (.seq (.sh (.cup n)) (.pos (n + 1))) u w := by
  have hmul : ∀ (c : ℂ) (f g : (Fin (n + 3) → Bool) → ℂ),
      (∑ v, f v * (c * g v)) = c * ∑ v, f v * g v := by
    intro c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [eval_seq, eval_seq]
  simp only [eval_sh_neg_decomp, eval_pos_decomp, mul_add, Finset.sum_add_distrib, hmul]
  simp only [← eval_seq, eval_rightId, eval_cup_sh_e, eval_shCup_e]
  ring

private lemma eval_bendCap (n : ℕ) (u : Fin (n + 3) → Bool) (w : Fin (n + 1) → Bool) :
    eval (.seq (.sh (.neg n)) (.cap (n + 1))) u w =
    eval (.seq (.pos (n + 1)) (.sh (.cap n))) u w := by
  have hstar : star (eval (.seq (.sh (.neg n)) (.cap (n + 1))) (flip (flip u)) (flip (flip w))) =
      star (eval (.seq (.pos (n + 1)) (.sh (.cap n))) (flip (flip u)) (flip (flip w))) := by
    rw [← eval_mirror, ← eval_mirror]
    exact eval_bend n (flip w) (flip u)
  rw [flip_invol, flip_invol] at hstar
  exact star_injective hstar

private lemma eval_bendCap' (n : ℕ) (u : Fin (n + 3) → Bool) (w : Fin (n + 1) → Bool) :
    eval (.seq (.sh (.pos n)) (.cap (n + 1))) u w =
    eval (.seq (.neg (n + 1)) (.sh (.cap n))) u w := by
  have hstar : star (eval (.seq (.sh (.pos n)) (.cap (n + 1))) (flip (flip u)) (flip (flip w))) =
      star (eval (.seq (.neg (n + 1)) (.sh (.cap n))) (flip (flip u)) (flip (flip w))) := by
    rw [← eval_mirror, ← eval_mirror]
    exact eval_bend' n (flip w) (flip u)
  rw [flip_invol, flip_invol] at hstar
  exact star_injective hstar

private lemma eval_cancel (n : ℕ) (u w : Fin (n + 2) → Bool) :
    eval (.seq (.pos n) (.neg n)) u w = eval (.id (n + 2)) u w := by
  have hmul : ∀ (c1 c2 : ℂ) (f g : (Fin (n + 2) → Bool) → ℂ),
      (∑ v, (c1 * f v) * (c2 * g v)) = (c1 * c2) * ∑ v, f v * g v := by
    intro c1 c2 f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [eval_seq]
  simp only [eval_pos_decomp, eval_neg_decomp, add_mul, mul_add, Finset.sum_add_distrib, hmul]
  simp only [← eval_seq, eval_leftId, eval_rightId, eval_e_sq]
  have hd : A ^ 2 + Ai ^ 2 + dVal = 0 := by rw [← hdVal]; ring
  calc (A * Ai) * eval (.id (n + 2)) u w + (Ai * Ai) * eval (.seq (.cap n) (.cup n)) u w +
        ((A * A) * eval (.seq (.cap n) (.cup n)) u w +
          (Ai * A) * (dVal * eval (.seq (.cap n) (.cup n)) u w))
      = (A * Ai) * eval (.id (n + 2)) u w +
        (A ^ 2 + Ai ^ 2 + (Ai * A) * dVal) * eval (.seq (.cap n) (.cup n)) u w := by ring
    _ = 1 * eval (.id (n + 2)) u w + (A ^ 2 + Ai ^ 2 + 1 * dVal) * eval (.seq (.cap n) (.cup n)) u w := by
        rw [hAAi, hAiA]
    _ = eval (.id (n + 2)) u w := by rw [one_mul, one_mul, hd, zero_mul, add_zero]

private lemma eval_cancel' (n : ℕ) (u w : Fin (n + 2) → Bool) :
    eval (.seq (.neg n) (.pos n)) u w = eval (.id (n + 2)) u w := by
  have hmul : ∀ (c1 c2 : ℂ) (f g : (Fin (n + 2) → Bool) → ℂ),
      (∑ v, (c1 * f v) * (c2 * g v)) = (c1 * c2) * ∑ v, f v * g v := by
    intro c1 c2 f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [eval_seq]
  simp only [eval_pos_decomp, eval_neg_decomp, add_mul, mul_add, Finset.sum_add_distrib, hmul]
  simp only [← eval_seq, eval_leftId, eval_rightId, eval_e_sq]
  have hd : A ^ 2 + Ai ^ 2 + dVal = 0 := by rw [← hdVal]; ring
  calc (Ai * A) * eval (.id (n + 2)) u w + (A * A) * eval (.seq (.cap n) (.cup n)) u w +
        ((Ai * Ai) * eval (.seq (.cap n) (.cup n)) u w +
          (A * Ai) * (dVal * eval (.seq (.cap n) (.cup n)) u w))
      = (Ai * A) * eval (.id (n + 2)) u w +
        (A ^ 2 + Ai ^ 2 + (A * Ai) * dVal) * eval (.seq (.cap n) (.cup n)) u w := by ring
    _ = 1 * eval (.id (n + 2)) u w + (A ^ 2 + Ai ^ 2 + 1 * dVal) * eval (.seq (.cap n) (.cup n)) u w := by
        rw [hAAi, hAiA]
    _ = eval (.id (n + 2)) u w := by rw [one_mul, one_mul, hd, zero_mul, add_zero]

private lemma eval_curl (n : ℕ) (u w : Fin (n + 1) → Bool) :
    eval (.seq (.seq (.cup (n + 1)) (.sh (.pos n))) (.cap (n + 1))) u w =
    (-A ^ 3) * eval (.id (n + 1)) u w := by
  have hmul : ∀ (c : ℂ) (f g : (Fin (n + 3) → Bool) → ℂ),
      (∑ t, f t * (c * g t)) = c * ∑ t, f t * g t := by
    intro c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  have h1 : ∀ v, eval (.seq (.cup (n + 1)) (.sh (.pos n))) u v =
      A * eval (.cup (n + 1)) u v + Ai * eval (.sh (.cup n)) u v := by
    intro v
    rw [eval_seq]
    simp only [eval_sh_pos_decomp, mul_add, Finset.sum_add_distrib, hmul, ← eval_seq,
      eval_rightId, eval_cup_sh_e]
  rw [eval_seq]
  simp only [h1, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ← eval_seq,
    eval_cup_cap_loop, eval_snake']
  calc A * (dVal * eval (.id (n + 1)) u w) + Ai * eval (.id (n + 1)) u w
      = (Ai + A * dVal) * eval (.id (n + 1)) u w := by ring
    _ = (-A ^ 3) * eval (.id (n + 1)) u w := by rw [hAi_loop]

private lemma eval_curl' (n : ℕ) (u w : Fin (n + 1) → Bool) :
    eval (.seq (.seq (.cup (n + 1)) (.sh (.neg n))) (.cap (n + 1))) u w =
    (-Ai ^ 3) * eval (.id (n + 1)) u w := by
  have hstar : star (eval (.seq (.seq (.cup (n + 1)) (.sh (.neg n))) (.cap (n + 1))) (flip (flip u)) (flip (flip w))) =
      star ((-Ai ^ 3) * eval (.id (n + 1)) (flip (flip u)) (flip (flip w))) := by
    rw [← eval_mirror, star_mul, hCurlUnit_star, ← eval_mirror]
    have hmir : mirror (.seq (.seq (.cup (n + 1)) (.sh (.neg n))) (.cap (n + 1))) =
        .seq (.cup (n + 1)) (.seq (.sh (.pos n)) (.cap (n + 1))) := rfl
    rw [hmir, ← eval_assoc, mul_comm]
    exact eval_curl n (flip w) (flip u)
  rw [flip_invol, flip_invol] at hstar
  exact star_injective hstar

private lemma eval_braid (n : ℕ) (u w : Fin (n + 3) → Bool) :
    eval (.seq (.seq (.pos (n + 1)) (.sh (.pos n))) (.pos (n + 1))) u w =
    eval (.seq (.seq (.sh (.pos n)) (.pos (n + 1))) (.sh (.pos n))) u w := by
  let e1 : D (n + 3) (n + 3) := .seq (.cap (n + 1)) (.cup (n + 1))
  let e2 : D (n + 3) (n + 3) := .sh (.seq (.cap n) (.cup n))
  have hmul : ∀ (c1 c2 : ℂ) (f g : (Fin (n + 3) → Bool) → ℂ),
      (∑ v, (c1 * f v) * (c2 * g v)) = (c1 * c2) * ∑ v, f v * g v := by
    intro c1 c2 f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  have hmul1 : ∀ (c : ℂ) (f g : (Fin (n + 3) → Bool) → ℂ),
      (∑ v, f v * (c * g v)) = c * ∑ v, f v * g v := by
    intro c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  have he2_sq : ∀ x y, eval (.seq e2 e2) x y = dVal * eval e2 x y := by
    intro x y
    rw [← eval_shSeq, eval_sh, eval_sh]
    split_ifs with h0
    · exact eval_e_sq n (x ∘ Fin.succ) (y ∘ Fin.succ)
    · ring
  have he121 : ∀ x y, eval (.seq (.seq e1 e2) e1) x y = eval e1 x y := by
    intro x y
    calc eval (.seq (.seq (.seq (.cap (n + 1)) (.cup (n + 1))) e2) (.seq (.cap (n + 1)) (.cup (n + 1)))) x y
        = eval (.seq (.cap (n + 1)) (.seq (.seq (.cup (n + 1)) e2) (.seq (.cap (n + 1)) (.cup (n + 1))))) x y := by
          rw [eval_assoc, eval_assoc]
          exact eval_seq_right _ (fun a b => (eval_assoc _ _ _ a b).symm) x y
      _ = eval (.seq (.cap (n + 1)) (.seq (.sh (.cup n)) (.seq (.cap (n + 1)) (.cup (n + 1))))) x y :=
          eval_seq_right _ (eval_seq_left _ (eval_cup_sh_e n)) x y
      _ = eval e1 x y := eval_seq_right _ (eval_shCup_e n) x y
  have he212 : ∀ x y, eval (.seq (.seq e2 e1) e2) x y = eval e2 x y := by
    intro x y
    calc eval (.seq (.seq e2 e1) e2) x y
        = eval (.seq (.seq (.seq (.sh (.cap n)) (.sh (.cup n))) e1) (.seq (.sh (.cap n)) (.sh (.cup n)))) x y := by
          rw [eval_seq_left _ (eval_seq_left _ (eval_shSeq (.cap n) (.cup n)))]
          exact eval_seq_right _ (eval_shSeq (.cap n) (.cup n)) x y
      _ = eval (.seq (.sh (.cap n)) (.seq (.seq (.sh (.cup n)) e1) (.seq (.sh (.cap n)) (.sh (.cup n))))) x y := by
          rw [eval_assoc, eval_assoc]
          exact eval_seq_right _ (fun a b => (eval_assoc _ _ _ a b).symm) x y
      _ = eval (.seq (.sh (.cap n)) (.seq (.cup (n + 1)) (.seq (.sh (.cap n)) (.sh (.cup n))))) x y :=
          eval_seq_right _ (eval_seq_left _ (eval_shCup_e n)) x y
      _ = eval (.seq (.sh (.cap n)) (.seq (.cup (n + 1)) e2)) x y :=
          eval_seq_right _ (eval_seq_right _ (fun a b => (eval_shSeq _ _ a b).symm)) x y
      _ = eval (.seq (.sh (.cap n)) (.sh (.cup n))) x y :=
          eval_seq_right _ (eval_cup_sh_e n) x y
      _ = eval e2 x y := (eval_shSeq (.cap n) (.cup n) x y).symm
  have h12 : ∀ x y, eval (.seq (.pos (n + 1)) (.sh (.pos n))) x y =
      A ^ 2 * eval (.id (n + 3)) x y + eval e1 x y + eval e2 x y + Ai ^ 2 * eval (.seq e1 e2) x y := by
    intro x y
    rw [eval_seq]
    simp only [eval_pos_decomp, eval_sh_pos_decomp, add_mul, mul_add, Finset.sum_add_distrib, hmul]
    simp only [← eval_seq, eval_leftId, eval_rightId]
    change A * A * eval (.id (n + 3)) x y + Ai * A * eval e1 x y +
      (A * Ai * eval e2 x y + Ai * Ai * eval (.seq e1 e2) x y) = _
    rw [hAAi, hAiA]; ring
  have h21 : ∀ x y, eval (.seq (.sh (.pos n)) (.pos (n + 1))) x y =
      A ^ 2 * eval (.id (n + 3)) x y + eval e1 x y + eval e2 x y + Ai ^ 2 * eval (.seq e2 e1) x y := by
    intro x y
    rw [eval_seq]
    simp only [eval_pos_decomp, eval_sh_pos_decomp, add_mul, mul_add, Finset.sum_add_distrib, hmul]
    simp only [← eval_seq, eval_leftId, eval_rightId]
    change A * A * eval (.id (n + 3)) x y + Ai * A * eval e2 x y +
      (A * Ai * eval e1 x y + Ai * Ai * eval (.seq e2 e1) x y) = _
    rw [hAAi, hAiA]; ring
  have hcoef : A ^ 2 * Ai + A + Ai * dVal + Ai ^ 2 * Ai = A := by
    have h0 : A ^ 2 * Ai = A := by calc A ^ 2 * Ai = A * (A * Ai) := by ring
      _ = A := by rw [hAAi, mul_one]
    rw [h0]
    calc A + A + Ai * dVal + Ai ^ 2 * Ai = A + (A + Ai * dVal) + Ai ^ 3 := by ring
      _ = A + (-Ai ^ 3) + Ai ^ 3 := by rw [hA_loop]
      _ = A := by ring
  have hcoef2 : Ai ^ 2 * A = Ai := by
    calc Ai ^ 2 * A = Ai * (Ai * A) := by ring
      _ = Ai := by rw [hAiA, mul_one]
  have hL : eval (.seq (.seq (.pos (n + 1)) (.sh (.pos n))) (.pos (n + 1))) u w =
      A ^ 3 * eval (.id (n + 3)) u w + A * eval e1 u w + A * eval e2 u w +
        Ai * eval (.seq e1 e2) u w + Ai * eval (.seq e2 e1) u w := by
    rw [eval_seq]
    simp only [h12, eval_pos_decomp, add_mul, mul_add, Finset.sum_add_distrib, hmul, hmul1]
    simp only [← eval_seq, eval_leftId, eval_rightId]
    change A ^ 2 * A * eval (.id (n + 3)) u w + A * eval e1 u w + A * eval e2 u w +
        Ai ^ 2 * A * eval (.seq e1 e2) u w +
        (A ^ 2 * Ai * eval e1 u w + Ai * eval (.seq e1 e1) u w + Ai * eval (.seq e2 e1) u w +
          Ai ^ 2 * Ai * eval (.seq (.seq e1 e2) e1) u w) = _
    rw [eval_e_sq (n + 1) u w, he121 u w]
    calc A ^ 2 * A * eval (.id (n + 3)) u w + A * eval e1 u w + A * eval e2 u w +
          Ai ^ 2 * A * eval (.seq e1 e2) u w +
          (A ^ 2 * Ai * eval e1 u w + Ai * (dVal * eval e1 u w) + Ai * eval (.seq e2 e1) u w +
            Ai ^ 2 * Ai * eval e1 u w)
        = A ^ 3 * eval (.id (n + 3)) u w +
          (A ^ 2 * Ai + A + Ai * dVal + Ai ^ 2 * Ai) * eval e1 u w +
          A * eval e2 u w + (Ai ^ 2 * A) * eval (.seq e1 e2) u w + Ai * eval (.seq e2 e1) u w := by ring
      _ = _ := by rw [hcoef, hcoef2]
  have hR : eval (.seq (.seq (.sh (.pos n)) (.pos (n + 1))) (.sh (.pos n))) u w =
      A ^ 3 * eval (.id (n + 3)) u w + A * eval e1 u w + A * eval e2 u w +
        Ai * eval (.seq e1 e2) u w + Ai * eval (.seq e2 e1) u w := by
    rw [eval_seq]
    simp only [h21, eval_sh_pos_decomp, add_mul, mul_add, Finset.sum_add_distrib, hmul, hmul1]
    simp only [← eval_seq, eval_leftId, eval_rightId]
    change A ^ 2 * A * eval (.id (n + 3)) u w + A * eval e1 u w + A * eval e2 u w +
        Ai ^ 2 * A * eval (.seq e2 e1) u w +
        (A ^ 2 * Ai * eval e2 u w + Ai * eval (.seq e1 e2) u w + Ai * eval (.seq e2 e2) u w +
          Ai ^ 2 * Ai * eval (.seq (.seq e2 e1) e2) u w) = _
    rw [he2_sq u w, he212 u w]
    calc A ^ 2 * A * eval (.id (n + 3)) u w + A * eval e1 u w + A * eval e2 u w +
          Ai ^ 2 * A * eval (.seq e2 e1) u w +
          (A ^ 2 * Ai * eval e2 u w + Ai * eval (.seq e1 e2) u w + Ai * (dVal * eval e2 u w) +
            Ai ^ 2 * Ai * eval e2 u w)
        = A ^ 3 * eval (.id (n + 3)) u w + A * eval e1 u w +
          (A ^ 2 * Ai + A + Ai * dVal + Ai ^ 2 * Ai) * eval e2 u w +
          Ai * eval (.seq e1 e2) u w + (Ai ^ 2 * A) * eval (.seq e2 e1) u w := by ring
      _ = _ := by rw [hcoef, hcoef2]
  rw [hL, hR]

private lemma eval_move {m n : ℕ} {a b : D m n} (h : Move a b) :
    ∃ k : ℤ, ∀ u v, eval a u v = (-A ^ 3) ^ k * eval b u v := by
  induction h with
  | before d _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k, fun u w => ?_⟩
    rw [eval_seq, eval_seq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by rw [hk]; ring
  | after d _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k, fun u w => ?_⟩
    rw [eval_seq, eval_seq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by rw [hk]; ring
  | beside _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k, fun u v => ?_⟩
    rw [eval_sh, eval_sh]; split_ifs
    · exact hk _ _
    · ring
  | leftId a => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_leftId a u v⟩
  | rightId a => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_rightId a u v⟩
  | assoc a b c => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_assoc a b c u v⟩
  | shId n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_shId n u v⟩
  | shSeq a b => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_shSeq a b u v⟩
  | disCup a => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_disCup a u v⟩
  | disCap a => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_disCap a u v⟩
  | disPos a => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_disPos a u v⟩
  | disNeg a => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_disNeg a u v⟩
  | snake n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_snake n u v⟩
  | snake' n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_snake' n u v⟩
  | bend n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_bend n u v⟩
  | bend' n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_bend' n u v⟩
  | bendCap n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_bendCap n u v⟩
  | bendCap' n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_bendCap' n u v⟩
  | cancel n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_cancel n u v⟩
  | cancel' n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_cancel' n u v⟩
  | braid n => exact ⟨0, fun u v => by rw [zpow_zero, one_mul]; exact eval_braid n u v⟩
  | curl n => exact ⟨1, fun u v => by rw [zpow_one]; exact eval_curl n u v⟩
  | curl' n => exact ⟨-1, fun u v => by rw [zpow_neg_one, hCurlA_inv]; exact eval_curl' n u v⟩

private def invI (a : D 0 0) : ℂ :=
  eval a ![] ![] * star (eval a ![] ![])

private lemma invI_invariant : invariant invI := by
  intro a b h
  obtain ⟨k, hk⟩ := eval_move h
  unfold invI
  rw [hk ![] ![], star_mul]
  calc (-A ^ 3) ^ k * eval b ![] ![] * (star (eval b ![] ![]) * star ((-A ^ 3) ^ k))
      = ((-A ^ 3) ^ k * star ((-A ^ 3) ^ k)) * (eval b ![] ![] * star (eval b ![] ![])) := by ring
    _ = 1 * (eval b ![] ![] * star (eval b ![] ![])) := by rw [hCurlA_mul_star]
    _ = eval b ![] ![] * star (eval b ![] ![]) := one_mul _

-- Weight conservation and U_q(sl_2) raising operator Emat
private def wt {n : ℕ} (u : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, if u i then (1 : ℤ) else -1

private lemma wt_cons1 {n : ℕ} (u : Fin (n + 1) → Bool) :
    wt u = (if u 0 then (1 : ℤ) else -1) + wt (u ∘ Fin.succ) := by
  unfold wt
  exact Fin.sum_univ_succ (fun i : Fin (n + 1) => if u i then (1 : ℤ) else -1)

private lemma wt_cons2 {n : ℕ} (u : Fin (n + 2) → Bool) :
    wt u = (if u 0 then (1 : ℤ) else -1) + (if u 1 then (1 : ℤ) else -1) +
      wt (fun i : Fin n => u i.succ.succ) := by
  rw [wt_cons1 u, wt_cons1 (u ∘ Fin.succ)]
  change (if u 0 then (1 : ℤ) else -1) + ((if u 1 then (1 : ℤ) else -1) + wt (fun i : Fin n => u i.succ.succ)) = _
  ring

private lemma cupW_ne_zero_wt {a b : Bool} (h : cupW a b ≠ 0) :
    (if a then (1 : ℤ) else -1) + (if b then (1 : ℤ) else -1) = 0 := by
  cases a <;> cases b <;> simp [cupW] at h ⊢

private lemma posW_ne_zero_wt {u0 u1 v0 v1 : Bool} (h : posW u0 u1 v0 v1 ≠ 0) :
    (if u0 then (1 : ℤ) else -1) + (if u1 then (1 : ℤ) else -1) =
    (if v0 then (1 : ℤ) else -1) + (if v1 then (1 : ℤ) else -1) := by
  cases u0 <;> cases u1 <;> cases v0 <;> cases v1 <;> simp [posW, cupW] at h ⊢

private lemma negW_ne_zero_wt {u0 u1 v0 v1 : Bool} (h : negW u0 u1 v0 v1 ≠ 0) :
    (if u0 then (1 : ℤ) else -1) + (if u1 then (1 : ℤ) else -1) =
    (if v0 then (1 : ℤ) else -1) + (if v1 then (1 : ℤ) else -1) := by
  cases u0 <;> cases u1 <;> cases v0 <;> cases v1 <;> simp [negW, cupW] at h ⊢

private lemma eval_wt : ∀ {m n : ℕ} (a : D m n) (u : Fin m → Bool) (v : Fin n → Bool),
    eval a u v ≠ 0 → wt u = wt v
  | _, _, .id _, u, v, h => by
    rw [eval_id] at h; split_ifs at h with heq
    · rw [heq]
    · exact (h rfl).elim
  | _, _, .cup n, u, v, h => by
    rw [eval_cup] at h; split_ifs at h with htail
    · rw [wt_cons2 v, cupW_ne_zero_wt h, zero_add]; congr 1; funext i; exact htail i
    · exact (h rfl).elim
  | _, _, .cap n, u, v, h => by
    rw [eval_cap] at h; split_ifs at h with htail
    · rw [wt_cons2 u, cupW_ne_zero_wt h, zero_add]; congr 1; funext i; exact htail i
    · exact (h rfl).elim
  | _, _, .pos n, u, v, h => by
    rw [eval_pos] at h; split_ifs at h with htail
    · rw [wt_cons2 u, wt_cons2 v, posW_ne_zero_wt h]
      congr 1; congr 1; funext i; exact htail i
    · exact (h rfl).elim
  | _, _, .neg n, u, v, h => by
    rw [eval_neg] at h; split_ifs at h with htail
    · rw [wt_cons2 u, wt_cons2 v, negW_ne_zero_wt h]
      congr 1; congr 1; funext i; exact htail i
    · exact (h rfl).elim
  | _, _, .sh a, u, v, h => by
    rw [eval_sh] at h; split_ifs at h with h0
    · rw [wt_cons1 u, wt_cons1 v, h0, eval_wt a (u ∘ Fin.succ) (v ∘ Fin.succ) h]
    · exact (h rfl).elim
  | _, _, .seq a b, u, w, h => by
    rw [eval_seq] at h
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (eval_wt a u v (left_ne_zero_of_mul hv)).trans (eval_wt b v w (right_ne_zero_of_mul hv))

private def KVal : Bool → ℂ
  | false => A ^ 2
  | true => Ai ^ 2

private def KProd {n : ℕ} (u : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, KVal (u i)

private lemma hA2_ne_zero : A ^ 2 ≠ 0 := by
  intro h0
  have h1 : A ^ 2 * Ai ^ 2 = 1 := by calc A ^ 2 * Ai ^ 2 = (A * Ai) ^ 2 := by ring
    _ = 1 := by rw [hAAi]; ring
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma KVal_eq_zpow (b : Bool) :
    KVal b = (A ^ 2) ^ (if b then (-1 : ℤ) else 1) := by
  cases b
  · simp [KVal]
  · simp only [KVal, ↓reduceIte, zpow_neg_one]
    exact (inv_eq_of_mul_eq_one_left (by calc Ai ^ 2 * A ^ 2 = (Ai * A) ^ 2 := by ring
      _ = 1 := by rw [hAiA]; ring)).symm

private lemma KProd_eq_zpow {n : ℕ} (u : Fin n → Bool) :
    KProd u = (A ^ 2) ^ (-wt u) := by
  have hfin : ∀ (s : Finset (Fin n)),
      (∏ i ∈ s, KVal (u i)) = (A ^ 2) ^ (-(∑ i ∈ s, if u i then (1 : ℤ) else -1)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, neg_add, zpow_add₀ hA2_ne_zero, ih, KVal_eq_zpow]
      congr 1; cases u a <;> simp
  exact hfin Finset.univ

private lemma KProd_eq_of_wt {m n : ℕ} {u : Fin m → Bool} {v : Fin n → Bool}
    (h : wt u = wt v) : KProd u = KProd v := by
  rw [KProd_eq_zpow, KProd_eq_zpow, h]

private def Emat (n : ℕ) (u w : Fin n → Bool) : ℂ :=
  ∑ k : Fin n, if w k = false ∧ u = Function.update w k true then
    ∏ j : Fin n, if k < j then KVal (w j) else 1 else 0

private lemma Emat_zero (u w : Fin 0 → Bool) : Emat 0 u w = 0 := by simp [Emat]

private lemma Emat_succ (n : ℕ) (u w : Fin (n + 1) → Bool) :
    Emat (n + 1) u w =
      (if w 0 = false ∧ u 0 = true ∧ u ∘ Fin.succ = w ∘ Fin.succ then KProd (w ∘ Fin.succ) else 0) +
      (if u 0 = w 0 then Emat n (u ∘ Fin.succ) (w ∘ Fin.succ) else 0) := by
  unfold Emat
  rw [Fin.sum_univ_succ]
  congr 1
  · have hiff : (w 0 = false ∧ u = Function.update w 0 true) ↔
        (w 0 = false ∧ u 0 = true ∧ u ∘ Fin.succ = w ∘ Fin.succ) := by
      constructor
      · rintro ⟨hw0, hu⟩; exact ⟨hw0, by simp [hu], by funext i; simp [hu]⟩
      · rintro ⟨hw0, hu0, hs⟩
        refine ⟨hw0, funext fun i => Fin.cases (by simp [hu0]) (fun j => ?_) i⟩
        rw [Function.update_of_ne (Fin.succ_ne_zero j)]
        exact congrFun hs j
    have hprod : (∏ j : Fin (n + 1), if (0 : Fin (n + 1)) < j then KVal (w j) else 1) =
        KProd (w ∘ Fin.succ) := by
      rw [Fin.prod_univ_succ]; simp [KProd]
    by_cases h : w 0 = false ∧ u 0 = true ∧ u ∘ Fin.succ = w ∘ Fin.succ
    · rw [if_pos (hiff.mpr h), if_pos h, hprod]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
  · by_cases h0 : u 0 = w 0
    · rw [if_pos h0]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : (w k.succ = false ∧ u = Function.update w k.succ true) ↔
          ((w ∘ Fin.succ) k = false ∧ u ∘ Fin.succ = Function.update (w ∘ Fin.succ) k true) := by
        constructor
        · rintro ⟨hwk, hu⟩; refine ⟨hwk, funext fun j => ?_⟩
          have := congrFun hu j.succ
          by_cases hjk : j = k
          · subst hjk; simp [this]
          · simp [hjk, this]
        · rintro ⟨hwk, hs⟩
          refine ⟨hwk, funext fun j => Fin.cases ?_ (fun j' => ?_) j⟩
          · rw [Function.update_of_ne (Fin.succ_ne_zero k).symm]; exact h0
          · have := congrFun hs j'
            by_cases hjk : j' = k
            · subst hjk; simpa using this
            · rw [Function.update_of_ne (by intro hc; exact hjk (Fin.succ_injective _ hc))]
              rw [Function.update_of_ne hjk] at this
              exact this
      have hprod : (∏ j : Fin (n + 1), if k.succ < j then KVal (w j) else 1) =
          ∏ j : Fin n, if k < j then KVal ((w ∘ Fin.succ) j) else 1 := by
        rw [Fin.prod_univ_succ]; simp
      by_cases hk : (w ∘ Fin.succ) k = false ∧ u ∘ Fin.succ = Function.update (w ∘ Fin.succ) k true
      · rw [if_pos (hiff.mpr hk), if_pos hk, hprod]
      · rw [if_neg (fun hc => hk (hiff.mp hc)), if_neg hk]
    · rw [if_neg h0]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]; rintro ⟨_, hu⟩; apply h0
      have := congrFun hu 0
      rw [Function.update_of_ne (Fin.succ_ne_zero k).symm] at this
      exact this

private lemma eval_Emat_cup (n : ℕ) (u : Fin n → Bool) (w : Fin (n + 2) → Bool) :
    ∑ v : Fin (n + 2) → Bool, eval (.cup n) u v * Emat (n + 2) v w =
    ∑ u' : Fin n → Bool, Emat n u u' * eval (.cup n) u' w := by
  rw [← Equiv.sum_comp cons2]
  simp only [Fintype.sum_prod_type]
  have hL : ∀ b0 b1 : Bool, ∀ t : Fin n → Bool,
      eval (.cup n) u (cons2 (b0, b1, t)) * Emat (n + 2) (cons2 (b0, b1, t)) w =
      (if t = u then 1 else 0) * (cupW b0 b1 * Emat (n + 2) (cons2 (b0, b1, u)) w) := by
    intro b0 b1 t
    rw [eval_cup]
    simp only [cons2_zero, cons2_one, cons2_tail]
    have ht : (∀ i : Fin n, u i = t i) ↔ t = u := ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [h]⟩
    simp only [ht]
    by_cases h : t = u
    · subst h; simp
    · simp [h]
  simp only [hL, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
  have hE : ∀ b0 b1 : Bool,
      Emat (n + 2) (cons2 (b0, b1, u)) w =
        (if w 0 = false ∧ b0 = true ∧ b1 = w 1 ∧ u = (fun i => w i.succ.succ) then
            KVal (w 1) * KProd (fun i => w i.succ.succ) else 0) +
        (if b0 = w 0 then
          (if w 1 = false ∧ b1 = true ∧ u = (fun i => w i.succ.succ) then
              KProd (fun i => w i.succ.succ) else 0) +
          (if b1 = w 1 then Emat n u (fun i => w i.succ.succ) else 0) else 0) := by
    intro b0 b1
    rw [Emat_succ, cons2_zero, cons2_succ, Emat_succ, cons1_zero, cons1_succ]
    congr 1
    have hiff : (w 0 = false ∧ b0 = true ∧ cons1 (b1, u) = w ∘ Fin.succ) ↔
        (w 0 = false ∧ b0 = true ∧ b1 = w 1 ∧ u = fun i => w i.succ.succ) :=
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, congrFun h3 0, funext fun i => congrFun h3 i.succ⟩,
       fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, funext fun j => Fin.cases h3 (fun i => congrFun h4 i) j⟩⟩
    have hK : KProd (w ∘ Fin.succ) = KVal (w 1) * KProd (fun i => w i.succ.succ) := by
      unfold KProd; exact Fin.prod_univ_succ (fun j => KVal ((w ∘ Fin.succ) j))
    by_cases h : w 0 = false ∧ b0 = true ∧ b1 = w 1 ∧ u = fun i => w i.succ.succ
    · rw [if_pos (hiff.mpr h), if_pos h, hK]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
  simp only [hE, mul_add, Finset.sum_add_distrib]
  have hsplit :
      (∑ b0 : Bool, ∑ b1 : Bool,
        cupW b0 b1 * (if b0 = w 0 then
          (if w 1 = false ∧ b1 = true ∧ u = fun i => w i.succ.succ then KProd (fun i => w i.succ.succ) else 0) +
          (if b1 = w 1 then Emat n u (fun i => w i.succ.succ) else 0) else 0)) =
      (∑ b0 : Bool, ∑ b1 : Bool,
        cupW b0 b1 * (if b0 = w 0 then
          if w 1 = false ∧ b1 = true ∧ u = fun i => w i.succ.succ then KProd (fun i => w i.succ.succ) else 0 else 0)) +
      (∑ b0 : Bool, ∑ b1 : Bool,
        cupW b0 b1 * (if b0 = w 0 then
          if b1 = w 1 then Emat n u (fun i => w i.succ.succ) else 0 else 0)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
    by_cases h0 : b0 = w 0 <;> simp [h0, mul_add]
  rw [hsplit, ← add_assoc]
  have hcancel :
      (∑ b0 : Bool, ∑ b1 : Bool,
          cupW b0 b1 * (if w 0 = false ∧ b0 = true ∧ b1 = w 1 ∧ u = (fun i => w i.succ.succ) then
            KVal (w 1) * KProd (fun i => w i.succ.succ) else 0)) +
      (∑ b0 : Bool, ∑ b1 : Bool,
          cupW b0 b1 * (if b0 = w 0 then
            if w 1 = false ∧ b1 = true ∧ u = (fun i => w i.succ.succ) then
              KProd (fun i => w i.succ.succ) else 0 else 0)) = 0 := by
    by_cases hw0 : w 0 = false <;> by_cases hw1 : w 1 = false <;>
      by_cases hu : u = fun i => w i.succ.succ
    · simp only [Fintype.sum_bool, hw0, hw1, hu, cupW, KVal]
      simp only [true_and, and_true, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        false_and, and_false, mul_zero, zero_mul, add_zero, zero_add]
      calc (-Complex.I * Ai) * (A ^ 2 * KProd fun i => w i.succ.succ) +
            Complex.I * A * KProd (fun i => w i.succ.succ)
          = Complex.I * A * (1 - Ai * A) * KProd (fun i => w i.succ.succ) := by ring
        _ = 0 := by rw [hAiA]; ring
    · simp [hw0, hw1, hu]
    · simp [hw0, hw1, hu, Fintype.sum_bool, cupW]
    · simp [hw0, hw1, hu]
    · simp [hw0, hw1, hu, Fintype.sum_bool, cupW]
    · simp [hw0, hw1, hu]
    · simp [hw0, hw1, hu, Fintype.sum_bool, cupW]
    · simp [hw0, hw1, hu]
  have htail :
      (∑ b0 : Bool, ∑ b1 : Bool,
          cupW b0 b1 * (if b0 = w 0 then if b1 = w 1 then Emat n u (fun i => w i.succ.succ) else 0 else 0)) =
      cupW (w 0) (w 1) * Emat n u (fun i => w i.succ.succ) := by
    simp only [Fintype.sum_bool]; cases w 0 <;> cases w 1 <;> simp
  have hRHS : (∑ u' : Fin n → Bool, Emat n u u' * eval (.cup n) u' w) =
      Emat n u (fun i => w i.succ.succ) * cupW (w 0) (w 1) := by
    simp only [eval_cup]
    have h1 : ∀ u' : Fin n → Bool, (∀ i : Fin n, u' i = w i.succ.succ) ↔ u' = fun i => w i.succ.succ :=
      fun u' => ⟨fun h => funext h, fun h i => by rw [h]⟩
    simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcancel, zero_add, htail, hRHS, mul_comm]

private lemma eval_Emat_cap (n : ℕ) (u : Fin (n + 2) → Bool) (w : Fin n → Bool) :
    ∑ v : Fin n → Bool, eval (.cap n) u v * Emat n v w =
    ∑ u' : Fin (n + 2) → Bool, Emat (n + 2) u u' * eval (.cap n) u' w := by
  have hLHS : (∑ v : Fin n → Bool, eval (.cap n) u v * Emat n v w) =
      cupW (u 0) (u 1) * Emat n (fun i => u i.succ.succ) w := by
    simp only [eval_cap]
    have h1 : ∀ v : Fin n → Bool, (∀ i : Fin n, u i.succ.succ = v i) ↔ v = fun i => u i.succ.succ :=
      fun v => ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [h]⟩
    simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hLHS, ← Equiv.sum_comp cons2]
  simp only [Fintype.sum_prod_type]
  have hR : ∀ b0 b1 : Bool, ∀ t : Fin n → Bool,
      Emat (n + 2) u (cons2 (b0, b1, t)) * eval (.cap n) (cons2 (b0, b1, t)) w =
      (if t = w then 1 else 0) * (Emat (n + 2) u (cons2 (b0, b1, w)) * cupW b0 b1) := by
    intro b0 b1 t
    rw [eval_cap]
    simp only [cons2_zero, cons2_one, cons2_tail]
    have ht : (∀ i : Fin n, t i = w i) ↔ t = w := ⟨fun h => funext h, fun h i => by rw [h]⟩
    simp only [ht]
    by_cases h : t = w
    · subst h; simp
    · simp [h]
  simp only [hR, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
  have hE : ∀ b0 b1 : Bool,
      Emat (n + 2) u (cons2 (b0, b1, w)) =
        (if b0 = false ∧ u 0 = true ∧ u 1 = b1 ∧ (fun i => u i.succ.succ) = w then
            KVal b1 * KProd w else 0) +
        (if u 0 = b0 then
          (if b1 = false ∧ u 1 = true ∧ (fun i => u i.succ.succ) = w then
              KProd w else 0) +
          (if u 1 = b1 then Emat n (fun i => u i.succ.succ) w else 0) else 0) := by
    intro b0 b1
    rw [Emat_succ, cons2_zero, cons2_succ, Emat_succ, cons1_zero, cons1_succ]
    congr 1
    have hiff : (b0 = false ∧ u 0 = true ∧ u ∘ Fin.succ = cons1 (b1, w)) ↔
        (b0 = false ∧ u 0 = true ∧ u 1 = b1 ∧ (fun i => u i.succ.succ) = w) :=
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, congrFun h3 0, funext fun i => congrFun h3 i.succ⟩,
       fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, funext fun j => Fin.cases h3 (fun i => congrFun h4 i) j⟩⟩
    have hK : KProd (cons1 (b1, w)) = KVal b1 * KProd w := by
      unfold KProd; exact Fin.prod_univ_succ (fun j => KVal (cons1 (b1, w) j))
    by_cases h : b0 = false ∧ u 0 = true ∧ u 1 = b1 ∧ (fun i => u i.succ.succ) = w
    · rw [if_pos (hiff.mpr h), if_pos h, hK]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
  simp only [hE, add_mul, Finset.sum_add_distrib]
  have hsplit :
      (∑ b0 : Bool, ∑ b1 : Bool,
        (if u 0 = b0 then
          (if b1 = false ∧ u 1 = true ∧ (fun i => u i.succ.succ) = w then KProd w else 0) +
          (if u 1 = b1 then Emat n (fun i => u i.succ.succ) w else 0) else 0) * cupW b0 b1) =
      (∑ b0 : Bool, ∑ b1 : Bool,
        (if u 0 = b0 then
          if b1 = false ∧ u 1 = true ∧ (fun i => u i.succ.succ) = w then KProd w else 0 else 0) * cupW b0 b1) +
      (∑ b0 : Bool, ∑ b1 : Bool,
        (if u 0 = b0 then
          if u 1 = b1 then Emat n (fun i => u i.succ.succ) w else 0 else 0) * cupW b0 b1) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
    by_cases h0 : u 0 = b0 <;> simp [h0, add_mul]
  rw [hsplit, ← add_assoc]
  have hcancel :
      (∑ b0 : Bool, ∑ b1 : Bool,
          (if b0 = false ∧ u 0 = true ∧ u 1 = b1 ∧ (fun i => u i.succ.succ) = w then
            KVal b1 * KProd w else 0) * cupW b0 b1) +
      (∑ b0 : Bool, ∑ b1 : Bool,
          (if u 0 = b0 then
            if b1 = false ∧ u 1 = true ∧ (fun i => u i.succ.succ) = w then
              KProd w else 0 else 0) * cupW b0 b1) = 0 := by
    by_cases hu0 : u 0 = true <;> by_cases hu1 : u 1 = true <;>
      by_cases huw : (fun i => u i.succ.succ) = w
    · simp only [Fintype.sum_bool, hu0, hu1, huw, cupW, KVal]
      simp only [true_and, and_true, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        false_and, and_false, mul_zero, zero_mul, add_zero, zero_add]
      calc Ai ^ 2 * KProd w * (Complex.I * A) + KProd w * (-Complex.I * Ai)
          = Complex.I * Ai * (Ai * A - 1) * KProd w := by ring
        _ = 0 := by rw [hAiA]; ring
    · simp [hu0, hu1, huw]
    · simp [hu0, hu1, huw, Fintype.sum_bool, cupW]
    · simp [hu0, hu1, huw]
    · simp [hu0, hu1, huw, Fintype.sum_bool, cupW]
    · simp [hu0, hu1, huw]
    · simp [hu0, hu1, huw, Fintype.sum_bool, cupW]
    · simp [hu0, hu1, huw]
  have htail :
      (∑ b0 : Bool, ∑ b1 : Bool,
          (if u 0 = b0 then if u 1 = b1 then Emat n (fun i => u i.succ.succ) w else 0 else 0) * cupW b0 b1) =
      Emat n (fun i => u i.succ.succ) w * cupW (u 0) (u 1) := by
    simp only [Fintype.sum_bool]; cases u 0 <;> cases u 1 <;> simp
  rw [hcancel, zero_add, htail, mul_comm]

private lemma eval_Emat_seq_aux {l m n : ℕ} (a : D l m) (b : D m n)
    (ha : ∀ u w, ∑ v, eval a u v * Emat m v w = ∑ u', Emat l u u' * eval a u' w)
    (hb : ∀ u w, ∑ v, eval b u v * Emat n v w = ∑ u', Emat m u u' * eval b u' w)
    (u : Fin l → Bool) (w : Fin n → Bool) :
    ∑ v, eval (.seq a b) u v * Emat n v w = ∑ u', Emat l u u' * eval (.seq a b) u' w := by
  simp only [eval_seq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : (∑ x, ∑ y, eval a u x * eval b x y * Emat n y w) =
      ∑ x, eval a u x * ∑ y, eval b x y * Emat n y w := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  rw [h1]
  simp only [hb]
  have h2 : (∑ x, eval a u x * ∑ z, Emat m x z * eval b z w) =
      ∑ z, (∑ x, eval a u x * Emat m x z) * eval b z w := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  rw [h2]
  simp only [ha, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun z _ => mul_assoc _ _ _

private lemma eval_Emat_id (n : ℕ) (u w : Fin n → Bool) :
    ∑ v, eval (.id n) u v * Emat n v w = ∑ u', Emat n u u' * eval (.id n) u' w := by
  simp only [eval_id, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma eval_Emat : ∀ {m n : ℕ} (a : D m n) (u : Fin m → Bool) (w : Fin n → Bool),
    ∑ v : Fin n → Bool, eval a u v * Emat n v w =
    ∑ u' : Fin m → Bool, Emat m u u' * eval a u' w
  | _, _, .id n, u, w => eval_Emat_id n u w
  | _, _, .cup n, u, w => eval_Emat_cup n u w
  | _, _, .cap n, u, w => eval_Emat_cap n u w
  | _, _, .pos n, u, w => by
    simp only [eval_pos_decomp, add_mul, mul_add, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul : ∀ (c : ℂ) (f g : (Fin (n + 2) → Bool) → ℂ),
        (∑ v, f v * (c * g v)) = c * ∑ v, f v * g v := by
      intro c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hmul, hmul, eval_Emat_id (n + 2) u w,
      eval_Emat_seq_aux (.cap n) (.cup n) (eval_Emat_cap n) (eval_Emat_cup n) u w]
  | _, _, .neg n, u, w => by
    simp only [eval_neg_decomp, add_mul, mul_add, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul : ∀ (c : ℂ) (f g : (Fin (n + 2) → Bool) → ℂ),
        (∑ v, f v * (c * g v)) = c * ∑ v, f v * g v := by
      intro c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hmul, hmul, eval_Emat_id (n + 2) u w,
      eval_Emat_seq_aux (.cap n) (.cup n) (eval_Emat_cap n) (eval_Emat_cup n) u w]
  | m + 1, n + 1, .sh a, u, w => by
    rw [← Equiv.sum_comp cons1, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp cons1, Fintype.sum_prod_type]
    have hL : ∀ b : Bool, ∀ t : Fin n → Bool,
        eval (.sh a) u (cons1 (b, t)) * Emat (n + 1) (cons1 (b, t)) w =
        (if b = u 0 then 1 else 0) *
          (eval a (u ∘ Fin.succ) t * Emat (n + 1) (cons1 (u 0, t)) w) := by
      intro b t
      rw [eval_sh, cons1_zero, cons1_succ]
      by_cases h : b = u 0
      · subst h; simp
      · simp [h, eq_comm]
    have hR : ∀ b : Bool, ∀ t : Fin m → Bool,
        Emat (m + 1) u (cons1 (b, t)) * eval (.sh a) (cons1 (b, t)) w =
        (if b = w 0 then 1 else 0) *
          (Emat (m + 1) u (cons1 (w 0, t)) * eval a t (w ∘ Fin.succ)) := by
      intro b t
      rw [eval_sh, cons1_zero, cons1_succ]
      by_cases h : b = w 0
      · subst h; simp
      · simp [h]
    simp only [hL, hR, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
    simp only [Emat_succ, cons1_zero, cons1_succ, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · by_cases h0 : w 0 = false ∧ u 0 = true
      · rcases h0 with ⟨hw0, hu0⟩
        simp only [hw0, hu0, true_and, and_true, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases hne : eval a (u ∘ Fin.succ) (w ∘ Fin.succ) = 0
        · simp [hne]
        · rw [KProd_eq_of_wt (eval_wt a _ _ hne), mul_comm]
      · have hL0 : ∀ t : Fin n → Bool,
            (if w 0 = false ∧ u 0 = true ∧ t = w ∘ Fin.succ then KProd (w ∘ Fin.succ) else 0) = 0 := by
          intro t; rw [if_neg]; rintro ⟨h1, h2, _⟩; exact h0 ⟨h1, h2⟩
        have hR0 : ∀ t : Fin m → Bool,
            (if w 0 = false ∧ u 0 = true ∧ u ∘ Fin.succ = t then KProd t else 0) = 0 := by
          intro t; rw [if_neg]; rintro ⟨h1, h2, _⟩; exact h0 ⟨h1, h2⟩
        simp [hL0, hR0]
    · by_cases h0 : u 0 = w 0
      · simp only [if_pos h0]
        exact eval_Emat a (u ∘ Fin.succ) (w ∘ Fin.succ)
      · simp [if_neg h0]
  | _, _, .seq a b, u, w =>
    eval_Emat_seq_aux a b (eval_Emat a) (eval_Emat b) u w

-- 2-dimensional tangle space on D 0 4
private def vec (a : T) (v : Fin 4 → Bool) : ℂ := eval a ![] v

private def w1 (v : Fin 4 → Bool) : ℂ := cupW (v 0) (v 1) * cupW (v 2) (v 3)
private def w2 (v : Fin 4 → Bool) : ℂ := cupW (v 0) (v 3) * cupW (v 1) (v 2)

private def c1 (a : T) : ℂ := vec a ![false, true, true, false]
private def c2 (a : T) : ℂ := -Ai ^ 2 * vec a ![false, false, true, true]

private lemma vec_wt (a : T) (v : Fin 4 → Bool) (h : vec a v ≠ 0) : wt v = 0 := by
  have := eval_wt a ![] v h
  simpa [wt] using this.symm

private lemma vec_Emat (a : T) (w : Fin 4 → Bool) :
    ∑ v : Fin 4 → Bool, vec a v * Emat 4 v w = 0 := by
  have h := eval_Emat a ![] w
  simp only [Emat_zero, zero_mul, Finset.sum_const_zero] at h
  exact h

private lemma eval_Emat_vec_at (a : T) (w : Fin 4 → Bool) :
    ∑ k : Fin 4, (if w k = false then
      (∏ j : Fin 4, if k < j then KVal (w j) else 1) * vec a (Function.update w k true) else 0) = 0 := by
  have h := vec_Emat a w
  simp only [Emat, Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hwk : w k = false
  · simp only [hwk, true_and, ↓reduceIte, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [mul_comm]
  · simp [hwk]

private lemma vec_decomp (a : T) (v : Fin 4 → Bool) :
    vec a v = c1 a * w1 v + c2 a * w2 v := by
  have heq1 := eval_Emat_vec_at a ![false, false, false, true]
  have heq2 := eval_Emat_vec_at a ![false, false, true, false]
  have heq3 := eval_Emat_vec_at a ![false, true, false, false]
  have heq4 := eval_Emat_vec_at a ![true, false, false, false]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four] at heq1 heq2 heq3 heq4
  have u_0011 : Function.update ![false, false, false, true] 2 true = ![false, false, true, true] := by funext i; fin_cases i <;> rfl
  have u_0101 : Function.update ![false, false, false, true] 1 true = ![false, true, false, true] := by funext i; fin_cases i <;> rfl
  have u_1001 : Function.update ![false, false, false, true] 0 true = ![true, false, false, true] := by funext i; fin_cases i <;> rfl
  have u2_0011 : Function.update ![false, false, true, false] 3 true = ![false, false, true, true] := by funext i; fin_cases i <;> rfl
  have u2_0110 : Function.update ![false, false, true, false] 1 true = ![false, true, true, false] := by funext i; fin_cases i <;> rfl
  have u2_1010 : Function.update ![false, false, true, false] 0 true = ![true, false, true, false] := by funext i; fin_cases i <;> rfl
  have u3_0101 : Function.update ![false, true, false, false] 3 true = ![false, true, false, true] := by funext i; fin_cases i <;> rfl
  have u3_0110 : Function.update ![false, true, false, false] 2 true = ![false, true, true, false] := by funext i; fin_cases i <;> rfl
  have u3_1100 : Function.update ![false, true, false, false] 0 true = ![true, true, false, false] := by funext i; fin_cases i <;> rfl
  have u4_1001 : Function.update ![true, false, false, false] 3 true = ![true, false, false, true] := by funext i; fin_cases i <;> rfl
  have u4_1010 : Function.update ![true, false, false, false] 2 true = ![true, false, true, false] := by funext i; fin_cases i <;> rfl
  have u4_1100 : Function.update ![true, false, false, false] 1 true = ![true, true, false, false] := by funext i; fin_cases i <;> rfl
  simp only [u_0011, u_0101, u_1001, u2_0011, u2_0110, u2_1010,
    u3_0101, u3_0110, u3_1100, u4_1001, u4_1010, u4_1100,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    KVal, Fin.isValue, Fin.lt_def] at heq1 heq2 heq3 heq4
  have hfin_vals : ((0 : Fin 4).val = 0) ∧ ((1 : Fin 4).val = 1) ∧ ((2 : Fin 4).val = 2) ∧ ((3 : Fin 4).val = 3) :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [hfin_vals.1, hfin_vals.2.1, hfin_vals.2.2.1, hfin_vals.2.2.2] at heq1 heq2 heq3 heq4
  norm_num at heq1 heq2 heq3 heq4
  set v0011 := vec a ![false, false, true, true]
  set v0101 := vec a ![false, true, false, true]
  set v0110 := vec a ![false, true, true, false]
  set v1001 := vec a ![true, false, false, true]
  set v1010 := vec a ![true, false, true, false]
  set v1100 := vec a ![true, true, false, false]
  have hA2Ai2 : A ^ 2 * Ai ^ 2 = 1 := by calc A ^ 2 * Ai ^ 2 = (A * Ai) ^ 2 := by ring
    _ = 1 := by rw [hAAi]; ring
  have hA4Ai4 : A ^ 4 * Ai ^ 4 = 1 := by calc A ^ 4 * Ai ^ 4 = (A * Ai) ^ 4 := by ring
    _ = 1 := by rw [hAAi]; ring
  have e1 : A ^ 2 * v1001 + v0101 + Ai ^ 2 * v0011 = 0 := by
    linear_combination heq1 - v1001 * A ^ 2 * hA2Ai2 - v0101 * hA2Ai2
  have e2 : A ^ 2 * v1010 + v0110 + v0011 = 0 := by
    linear_combination heq2 - v1010 * A ^ 2 * hA2Ai2 - v0110 * hA2Ai2
  have e3 : A ^ 2 * v1100 + A ^ 2 * v0110 + v0101 = 0 := by
    linear_combination heq3 - v1100 * A ^ 2 * hA2Ai2
  have e4 : A ^ 4 * v1100 + A ^ 2 * v1010 + v1001 = 0 := by
    linear_combination heq4
  have hv1010 : v1010 = -Ai ^ 2 * c1 a + c2 a := by
    change v1010 = -Ai ^ 2 * v0110 + -Ai ^ 2 * v0011
    linear_combination Ai ^ 2 * e2 - v1010 * hA2Ai2
  have h1plusA4 : (1 + A ^ 4 : ℂ) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp [A, pow_succ] at hre; norm_num at hre
  have hv1100 : v1100 = -Ai ^ 2 * c2 a := by
    have hsub : A ^ 2 * (1 + A ^ 4) * (v1100 - Ai ^ 4 * v0011) = 0 := by
      linear_combination e3 - e1 + A ^ 2 * e4 - A ^ 2 * e2 -
        (v0011 * A ^ 2) * hA4Ai4 - (v0011 * Ai ^ 2) * hA2Ai2
    have hcomb : (1 + A ^ 4) * (v1100 - Ai ^ 4 * v0011) = 0 :=
      (mul_eq_zero.mp (by linear_combination hsub)).resolve_left hA2_ne_zero
    have hres : v1100 = Ai ^ 4 * v0011 := sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left h1plusA4)
    rw [hres]; change Ai ^ 4 * v0011 = -Ai ^ 2 * (-Ai ^ 2 * v0011); ring
  have hv1001 : v1001 = c1 a := by
    have hv1100' : v1100 = Ai ^ 4 * v0011 := by rw [hv1100]; change -Ai ^ 2 * (-Ai ^ 2 * v0011) = _; ring
    change v1001 = v0110
    linear_combination e4 - e2 - A ^ 4 * hv1100' - v0011 * hA4Ai4
  have hv0101 : v0101 = -A ^ 2 * c1 a + c2 a := by
    have hv1001' : v1001 = v0110 := hv1001
    change v0101 = -A ^ 2 * v0110 + -Ai ^ 2 * v0011
    linear_combination e1 - A ^ 2 * hv1001'
  have hv0011 : v0011 = -A ^ 2 * c2 a := by
    change v0011 = -A ^ 2 * (-Ai ^ 2 * v0011)
    linear_combination -v0011 * hA2Ai2
  have hv_eq : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  rw [hv_eq]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hAAi' : A * Ai = 1 := hAAi
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3
  · have hz : vec a ![false, false, false, false] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]
  · have hz : vec a ![false, false, false, true] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]
  · have hz : vec a ![false, false, true, false] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]
  · change v0011 = c1 a * w1 ![false, false, true, true] + c2 a * w2 ![false, false, true, true]
    rw [hv0011]; simp only [w1, w2, cupW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -c2 a * A ^ 2 * hI2
  · have hz : vec a ![false, true, false, false] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]
  · change v0101 = c1 a * w1 ![false, true, false, true] + c2 a * w2 ![false, true, false, true]
    rw [hv0101]; simp only [w1, w2, cupW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -c1 a * A ^ 2 * hI2 + c2 a * hI2 + c2 a * Complex.I ^ 2 * hAAi'
  · change v0110 = c1 a * w1 ![false, true, true, false] + c2 a * w2 ![false, true, true, false]
    simp only [c1, w1, w2, cupW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination v0110 * hI2 + v0110 * Complex.I ^ 2 * hAAi'
  · have hz : vec a ![false, true, true, true] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]
  · have hz : vec a ![true, false, false, false] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]
  · change v1001 = c1 a * w1 ![true, false, false, true] + c2 a * w2 ![true, false, false, true]
    rw [hv1001]; simp only [w1, w2, cupW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination c1 a * hI2 + c1 a * Complex.I ^ 2 * hAAi'
  · change v1010 = c1 a * w1 ![true, false, true, false] + c2 a * w2 ![true, false, true, false]
    rw [hv1010]; simp only [w1, w2, cupW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -c1 a * Ai ^ 2 * hI2 + c2 a * hI2 + c2 a * Complex.I ^ 2 * hAAi'
  · have hz : vec a ![true, false, true, true] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]
  · change v1100 = c1 a * w1 ![true, true, false, false] + c2 a * w2 ![true, true, false, false]
    rw [hv1100]; simp only [w1, w2, cupW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -c2 a * Ai ^ 2 * hI2
  · have hz : vec a ![true, true, false, true] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]
  · have hz : vec a ![true, true, true, false] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]
  · have hz : vec a ![true, true, true, true] = 0 := by
      by_contra hne; have := vec_wt a _ hne; simp [wt, Fin.sum_univ_four] at this
    simp [hz, w1, w2, cupW]

-- Explicit basis tangles e1, e2, and p1
private def tE1 : T := .seq (.cup 0) (.cup 2)
private def tE2 : T := .seq (.cup 0) (.sh (.cup 1))
private def tP1 : T := .seq tE1 (.sh (.pos 1))

private lemma vec_tE1 (v : Fin 4 → Bool) : vec tE1 v = w1 v := by
  simp only [vec, tE1, eval_seq, eval_cup, w1]
  have h1 : ∀ u : Fin 2 → Bool, (∀ i : Fin 2, u i = v i.succ.succ) ↔ u = fun i => v i.succ.succ :=
    fun u => ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, IsEmpty.forall_iff]
  rw [mul_comm]; rfl

private lemma vec_tE2 (v : Fin 4 → Bool) : vec tE2 v = w2 v := by
  simp only [vec, tE2, eval_seq, eval_cup, eval_sh, w2]
  have h1 : ∀ u : Fin 2 → Bool,
      (if u 0 = v 0 then if ∀ i : Fin 1, (u ∘ Fin.succ) i = (v ∘ Fin.succ) i.succ.succ then
        cupW ((v ∘ Fin.succ) 0) ((v ∘ Fin.succ) 1) else 0 else 0) =
      if u = ![v 0, v 3] then cupW (v 1) (v 2) else 0 := by
    intro u
    have hiff : (u 0 = v 0 ∧ ∀ i : Fin 1, (u ∘ Fin.succ) i = (v ∘ Fin.succ) i.succ.succ) ↔ u = ![v 0, v 3] :=
      ⟨fun ⟨h0, h1⟩ => funext fun i => by fin_cases i; exact h0; exact h1 0,
       fun h => by subst h; exact ⟨rfl, fun i => by fin_cases i; rfl⟩⟩
    by_cases h : u = ![v 0, v 3]
    · rcases hiff.mpr h with ⟨h0, h1⟩; rw [if_pos h0, if_pos h1, if_pos h]; rfl
    · by_cases h0 : u 0 = v 0
      · have h1 : ¬ ∀ i : Fin 1, (u ∘ Fin.succ) i = (v ∘ Fin.succ) i.succ.succ :=
          fun hc => h (hiff.mp ⟨h0, hc⟩)
        rw [if_pos h0, if_neg h1, if_neg h]
      · rw [if_neg h0, if_neg h]
  simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, IsEmpty.forall_iff]
  rfl

private lemma c1_tE1 : c1 tE1 = 1 := by
  unfold c1; rw [vec_tE1]
  simp only [w1, cupW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (Complex.I * A) * (-Complex.I * Ai) = -(Complex.I ^ 2) * (A * Ai) := by ring
    _ = 1 := by rw [Complex.I_sq, hAAi]; ring

private lemma c2_tE1 : c2 tE1 = 0 := by unfold c2; rw [vec_tE1]; simp [w1, cupW]
private lemma c1_tE2 : c1 tE2 = 0 := by unfold c1; rw [vec_tE2]; simp [w2, cupW]

private lemma c2_tE2 : c2 tE2 = 1 := by
  unfold c2; rw [vec_tE2]
  simp only [w2, cupW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc -Ai ^ 2 * (Complex.I * A * (Complex.I * A)) = -(Complex.I ^ 2) * (Ai * A) ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq, hAiA]; ring

private lemma vec_seq_linear (a : T) (op : D 4 4) (v : Fin 4 → Bool) :
    vec (.seq a op) v = c1 a * vec (.seq tE1 op) v + c2 a * vec (.seq tE2 op) v := by
  change ∑ u, vec a u * eval op u v =
    c1 a * (∑ u, vec tE1 u * eval op u v) + c2 a * (∑ u, vec tE2 u * eval op u v)
  simp only [vec_decomp a, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    vec_tE1, vec_tE2]

private lemma vec_seq_pos2 (a : T) (v : Fin 4 → Bool) :
    vec (.seq a (.pos 2)) v = ((-Ai ^ 3) * c1 a + Ai * c2 a) * w1 v + (A * c2 a) * w2 v := by
  have hmul : ∀ {k : ℕ} (c : ℂ) (f g : (Fin k → Bool) → ℂ),
      (∑ u, f u * (c * g u)) = c * ∑ u, f u * g u := by
    intro k c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  have h1 : vec (.seq a (.pos 2)) v = A * vec a v + Ai * vec (.seq a (.seq (.cap 2) (.cup 2))) v := by
    unfold vec; rw [eval_seq]
    simp only [eval_pos_decomp, mul_add, Finset.sum_add_distrib, hmul, ← eval_seq, eval_rightId]
  have he1 : vec (.seq tE1 (.seq (.cap 2) (.cup 2))) v = dVal * w1 v := by
    unfold vec tE1
    rw [← eval_assoc]
    have hl : ∀ u, eval (.seq (.seq (.cup 0) (.cup 2)) (.cap 2)) ![] u = dVal * eval (.cup 0) ![] u := by
      intro u; rw [eval_assoc, eval_seq]
      simp only [eval_cup_cap_loop, hmul, ← eval_seq, eval_rightId]
    rw [eval_seq]
    simp only [hl, mul_assoc, ← Finset.mul_sum, ← eval_seq]
    exact congrArg (dVal * ·) (vec_tE1 v)
  have he2 : vec (.seq tE2 (.seq (.cap 2) (.cup 2))) v = w1 v := by
    unfold vec tE2
    rw [← eval_assoc, eval_seq_left _ (eval_assoc (.cup 0) (.sh (.cup 1)) (.cap 2))]
    rw [eval_seq_left _ (eval_seq_right (.cup 0) (eval_snake' 1))]
    rw [eval_seq_left _ (eval_rightId (.cup 0))]
    exact vec_tE1 v
  rw [h1, vec_seq_linear, he1, he2, vec_decomp a v]
  calc A * (c1 a * w1 v + c2 a * w2 v) + Ai * (c1 a * (dVal * w1 v) + c2 a * w1 v)
      = ((A + Ai * dVal) * c1 a + Ai * c2 a) * w1 v + A * c2 a * w2 v := by ring
    _ = ((-Ai ^ 3) * c1 a + Ai * c2 a) * w1 v + (A * c2 a) * w2 v := by rw [hA_loop]

private lemma vec_seq_shPos1 (a : T) (v : Fin 4 → Bool) :
    vec (.seq a (.sh (.pos 1))) v =
      (A * c1 a) * w1 v + (Ai * c1 a + (-Ai ^ 3) * c2 a) * w2 v := by
  have hmul : ∀ {k : ℕ} (c : ℂ) (f g : (Fin k → Bool) → ℂ),
      (∑ u, f u * (c * g u)) = c * ∑ u, f u * g u := by
    intro k c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  have h1 : vec (.seq a (.sh (.pos 1))) v =
      A * vec a v + Ai * vec (.seq a (.sh (.seq (.cap 1) (.cup 1)))) v := by
    unfold vec; rw [eval_seq]
    simp only [eval_sh_pos_decomp, mul_add, Finset.sum_add_distrib, hmul, ← eval_seq, eval_rightId]
  have he1 : vec (.seq tE1 (.sh (.seq (.cap 1) (.cup 1)))) v = w2 v := by
    unfold vec tE1
    rw [eval_assoc, eval_seq_right _ (eval_cup_sh_e 1)]
    exact vec_tE2 v
  have he2 : vec (.seq tE2 (.sh (.seq (.cap 1) (.cup 1)))) v = dVal * w2 v := by
    unfold vec tE2
    rw [eval_assoc, eval_seq_right _ (fun x y => (eval_shSeq (.cup 1) (.seq (.cap 1) (.cup 1)) x y).symm)]
    have hl : ∀ u, eval (.sh (.seq (.cup 1) (.seq (.cap 1) (.cup 1)))) u v = dVal * eval (.sh (.cup 1)) u v := by
      intro u
      rw [eval_sh, eval_sh]; split_ifs with h0
      · rw [← eval_assoc, eval_seq]
        simp only [eval_cup_cap_loop, mul_assoc, ← Finset.mul_sum, ← eval_seq, eval_leftId]
      · ring
    rw [eval_seq]
    simp only [hl, hmul, ← eval_seq]
    exact congrArg (dVal * ·) (vec_tE2 v)
  rw [h1, vec_seq_linear, he1, he2, vec_decomp a v]
  calc A * (c1 a * w1 v + c2 a * w2 v) + Ai * (c1 a * w2 v + c2 a * (dVal * w2 v))
      = A * c1 a * w1 v + (Ai * c1 a + (A + Ai * dVal) * c2 a) * w2 v := by ring
    _ = (A * c1 a) * w1 v + (Ai * c1 a + (-Ai ^ 3) * c2 a) * w2 v := by rw [hA_loop]

private lemma vec_seq_shShPos0 (a : T) (v : Fin 4 → Bool) :
    vec (.seq a (.sh (.sh (.pos 0)))) v =
      ((-Ai ^ 3) * c1 a + Ai * c2 a) * w1 v + (A * c2 a) * w2 v := by
  have hmul : ∀ {k : ℕ} (c : ℂ) (f g : (Fin k → Bool) → ℂ),
      (∑ u, f u * (c * g u)) = c * ∑ u, f u * g u := by
    intro k c f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  have hsh2 : ∀ u1 u2 : Fin 4 → Bool, eval (.sh (.sh (.pos 0))) u1 u2 =
      A * eval (.id 4) u1 u2 + Ai * eval (.sh (.sh (.seq (.cap 0) (.cup 0)))) u1 u2 := by
    intro u1 u2
    rw [eval_sh, eval_sh (.sh (.seq (.cap 0) (.cup 0)))]
    by_cases h0 : u1 0 = u2 0
    · rw [if_pos h0, if_pos h0, eval_sh_pos_decomp]
      have hsh := eval_shId 3 u1 u2
      rw [eval_sh, if_pos h0] at hsh; rw [hsh]
    · have hne : u1 ≠ u2 := fun hc => h0 (by rw [hc])
      rw [if_neg h0, if_neg h0, eval_id, if_neg hne]; ring
  have h1 : vec (.seq a (.sh (.sh (.pos 0)))) v =
      A * vec a v + Ai * vec (.seq a (.sh (.sh (.seq (.cap 0) (.cup 0))))) v := by
    unfold vec; rw [eval_seq]
    simp only [hsh2, mul_add, Finset.sum_add_distrib, hmul, ← eval_seq, eval_rightId]
  have he1 : vec (.seq tE1 (.sh (.sh (.seq (.cap 0) (.cup 0))))) v = dVal * w1 v := by
    unfold vec tE1
    rw [eval_assoc, eval_seq_right _ (eval_disCup (.seq (.cap 0) (.cup 0))), ← eval_assoc]
    have hl : ∀ u, eval (.seq (.cup 0) (.seq (.cap 0) (.cup 0))) ![] u = dVal * eval (.cup 0) ![] u := by
      intro u; rw [← eval_assoc, eval_seq]
      simp only [eval_cup_cap_loop, mul_assoc, ← Finset.mul_sum, ← eval_seq, eval_leftId]
    rw [eval_seq]
    simp only [hl, mul_assoc, ← Finset.mul_sum, ← eval_seq]
    exact congrArg (dVal * ·) (vec_tE1 v)
  have he2 : vec (.seq tE2 (.sh (.sh (.seq (.cap 0) (.cup 0))))) v = w1 v := by
    unfold vec tE2
    rw [eval_assoc, eval_seq_right _ (fun x y => (eval_shSeq (.cup 1) (.sh (.seq (.cap 0) (.cup 0))) x y).symm)]
    rw [eval_seq_right _ (eval_sh_congr (eval_cup_sh_e 0))]
    rw [eval_disCup (.cup 0)]
    exact vec_tE1 v
  rw [h1, vec_seq_linear, he1, he2, vec_decomp a v]
  calc A * (c1 a * w1 v + c2 a * w2 v) + Ai * (c1 a * (dVal * w1 v) + c2 a * w1 v)
      = ((A + Ai * dVal) * c1 a + Ai * c2 a) * w1 v + A * c2 a * w2 v := by ring
    _ = ((-Ai ^ 3) * c1 a + Ai * c2 a) * w1 v + (A * c2 a) * w2 v := by rw [hA_loop]

private lemma c1_c2_of_decomp (a : T) (x y : ℂ) (h : ∀ v, vec a v = x * w1 v + y * w2 v) :
    c1 a = x ∧ c2 a = y := by
  have h1 : c1 a = x := by
    unfold c1; rw [h]
    have hw1 : w1 ![false, true, true, false] = 1 := by
      have := c1_tE1; unfold c1 at this; rw [vec_tE1] at this; exact this
    have hw2 : w2 ![false, true, true, false] = 0 := by simp [w2, cupW]
    rw [hw1, hw2]; ring
  have h2 : c2 a = y := by
    unfold c2; rw [h]
    have hw1 : w1 ![false, false, true, true] = 0 := by simp [w1, cupW]
    have hw2 : -Ai ^ 2 * w2 ![false, false, true, true] = 1 := by
      have := c2_tE2; unfold c2 at this; rw [vec_tE2] at this; exact this
    rw [hw1]; linear_combination y * hw2
  exact ⟨h1, h2⟩

private lemma c1_c2_turn (a : T) :
    c1 (turn a) = (-Ai ^ 3) * c2 a ∧ c2 (turn a) = (-Ai ^ 3) * c1 a := by
  let a1 : T := .seq a (.pos 2)
  let a2 : T := .seq a1 (.sh (.pos 1))
  have ha1 : c1 a1 = (-Ai ^ 3) * c1 a + Ai * c2 a ∧ c2 a1 = A * c2 a :=
    c1_c2_of_decomp a1 _ _ (vec_seq_pos2 a)
  have ha2 : c1 a2 = A * c1 a1 ∧ c2 a2 = Ai * c1 a1 + (-Ai ^ 3) * c2 a1 :=
    c1_c2_of_decomp a2 _ _ (vec_seq_shPos1 a1)
  have ha3 : c1 (turn a) = (-Ai ^ 3) * c1 a2 + Ai * c2 a2 ∧ c2 (turn a) = A * c2 a2 :=
    c1_c2_of_decomp (turn a) _ _ (vec_seq_shShPos0 a2)
  have hA2Ai2 : A ^ 2 * Ai ^ 2 = 1 := by calc A ^ 2 * Ai ^ 2 = (A * Ai) ^ 2 := by ring
    _ = 1 := by rw [hAAi]; ring
  have h1 : c1 (turn a) = (-Ai ^ 3) * c2 a := by
    rw [ha3.1, ha2.1, ha2.2, ha1.1, ha1.2]
    linear_combination
      c1 a * (Ai ^ 5 * hAAi) +
      c2 a * (-2 * Ai ^ 3 * hAAi)
  have h2 : c2 (turn a) = (-Ai ^ 3) * c1 a := by
    rw [ha3.2, ha2.2, ha1.1, ha1.2]
    linear_combination
      c1 a * (-Ai ^ 3 * hAAi) +
      c2 a * (Ai * hAAi - Ai * hA2Ai2)
  exact ⟨h1, h2⟩

private lemma c1_c2_tP1 : c1 tP1 = A ∧ c2 tP1 = Ai := by
  apply c1_c2_of_decomp
  intro v
  have h := vec_seq_shPos1 tE1 v
  rw [c1_tE1, c2_tE1] at h
  change vec (.seq tE1 (.sh (.pos 1))) v = A * w1 v + Ai * w2 v
  linear_combination h

-- Pairing formula for eval (D.seq a (mirror b))
private lemma sum_w1_w1 : ∑ v : Fin 4 → Bool, w1 v * w1 v = dVal ^ 2 := by
  let he2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2], invFun := fun f => (f 0, f 1),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun f => by funext i; fin_cases i <;> rfl }
  have h : (∑ v : Fin 4 → Bool, w1 v * w1 v) =
      (∑ b0 : Bool, ∑ b1 : Bool, cupW b0 b1 * cupW b0 b1) *
      (∑ b2 : Bool, ∑ b3 : Bool, cupW b2 b3 * cupW b2 b3) := by
    rw [← Equiv.sum_comp cons2]
    simp only [Fintype.sum_prod_type, ← Equiv.sum_comp he2, w1, cons2_zero, cons2_one,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b3 _ => ?_
    change cupW b0 b1 * cupW b2 b3 * (cupW b0 b1 * cupW b2 b3) = _
    ring
  rw [h, cupW_loop, sq]

private lemma sum_w2_w2 : ∑ v : Fin 4 → Bool, w2 v * w2 v = dVal ^ 2 := by
  let he2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2], invFun := fun f => (f 0, f 1),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun f => by funext i; fin_cases i <;> rfl }
  have h : (∑ v : Fin 4 → Bool, w2 v * w2 v) =
      (∑ b0 : Bool, ∑ b3 : Bool, cupW b0 b3 * cupW b0 b3) *
      (∑ b1 : Bool, ∑ b2 : Bool, cupW b1 b2 * cupW b1 b2) := by
    rw [← Equiv.sum_comp cons2]
    simp only [Fintype.sum_prod_type, ← Equiv.sum_comp he2, w2, cons2_zero, cons2_one,
      Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      arg 2; ext b0
      rw [Finset.sum_comm]
      arg 2; ext b1
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b3 _ => ?_
    change cupW b0 b3 * cupW b1 b2 * (cupW b0 b3 * cupW b1 b2) = _
    ring
  rw [h, cupW_loop, sq]

private lemma sum_w1_w2 : ∑ v : Fin 4 → Bool, w1 v * w2 v = dVal := by
  let he2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2], invFun := fun f => (f 0, f 1),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun f => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp cons2]
  simp only [Fintype.sum_prod_type, ← Equiv.sum_comp he2, w1, w2, cons2_zero, cons2_one]
  have hterm : ∀ b0 b1 b2 b3 : Bool,
      cupW b0 b1 * cupW (cons2 (b0, b1, he2 (b2, b3)) 2) (cons2 (b0, b1, he2 (b2, b3)) 3) *
      (cupW b0 (cons2 (b0, b1, he2 (b2, b3)) 3) * cupW b1 (cons2 (b0, b1, he2 (b2, b3)) 2)) =
      cupW b0 b3 * cupW b0 b1 * (cupW b1 b2 * cupW b2 b3) := by
    intro b0 b1 b2 b3
    change cupW b0 b1 * cupW b2 b3 * (cupW b0 b3 * cupW b1 b2) = _; ring
  simp only [hterm]
  have hinner : ∀ b0 b1 b3 : Bool,
      (∑ b2 : Bool, cupW b0 b3 * cupW b0 b1 * (cupW b1 b2 * cupW b2 b3)) =
      cupW b0 b3 * cupW b0 b1 * (if b1 = b3 then 1 else 0) := by
    intro b0 b1 b3; rw [← Finset.mul_sum, cupW_snake]
  have h1 : ∀ b0 b1 : Bool,
      (∑ b2 : Bool, ∑ b3 : Bool, cupW b0 b3 * cupW b0 b1 * (cupW b1 b2 * cupW b2 b3)) =
      cupW b0 b1 * cupW b0 b1 := by
    intro b0 b1
    rw [Finset.sum_comm]
    simp only [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [h1]
  exact cupW_loop

private lemma star_w1_flip (v : Fin 4 → Bool) : star (w1 (flip v)) = w1 v := by
  simp only [w1, flip, star_mul, star_cupW, mul_comm]

private lemma star_w2_flip (v : Fin 4 → Bool) : star (w2 (flip v)) = w2 v := by
  simp only [w2, flip, star_mul, star_cupW, mul_comm]

private def q1 (b : T) : ℂ := dVal ^ 2 * star (c1 b) + dVal * star (c2 b)
private def q2 (b : T) : ℂ := dVal * star (c1 b) + dVal ^ 2 * star (c2 b)

private lemma eval_pair (a b : T) :
    eval (.seq a (mirror b)) ![] ![] = c1 a * q1 b + c2 a * q2 b := by
  rw [eval_seq]
  have hm : ∀ v, eval (mirror b) v ![] = star (c1 b) * w1 v + star (c2 b) * w2 v := by
    intro v
    rw [eval_mirror]
    have hflip : flip (![] : Fin 0 → Bool) = ![] := by funext i; exact i.elim0
    rw [hflip]
    change star (vec b (flip v)) = _
    rw [vec_decomp b (flip v), star_add, star_mul, star_mul, star_w1_flip, star_w2_flip]
    ring
  change ∑ v : Fin 4 → Bool, vec a v * eval (mirror b) v ![] = _
  simp only [vec_decomp a, hm, add_mul, mul_add, Finset.sum_add_distrib]
  have hmul : ∀ (x y : ℂ) (f g : (Fin 4 → Bool) → ℂ),
      (∑ v, x * f v * (y * g v)) = x * y * ∑ v, f v * g v := by
    intro x y f g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [hmul, hmul, hmul, hmul, sum_w1_w1, sum_w2_w2, sum_w1_w2]
  have h21 : ∑ v : Fin 4 → Bool, w2 v * w1 v = dVal := by
    rw [← sum_w1_w2]; refine Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [h21]; unfold q1 q2; ring

private lemma invI_pair (a b : T) :
    invI (.seq a (mirror b)) =
      (c1 a * q1 b + c2 a * q2 b) * (star (c1 a) * star (q1 b) + star (c2 a) * star (q2 b)) := by
  unfold invI
  rw [eval_pair, star_add, star_mul, star_mul]
  ring

private lemma q1_q2_turn (b : T) :
    q1 (turn b) = (-A ^ 3) * q2 b ∧ q2 (turn b) = (-A ^ 3) * q1 b := by
  rcases c1_c2_turn b with ⟨h1, h2⟩
  unfold q1 q2
  rw [h1, h2, star_mul, star_mul, hCurlUnit_star]
  constructor <;> ring

private lemma invI_turn_turn_mirror (a b : T) :
    invI (.seq (turn a) (mirror (turn b))) = invI (.seq a (mirror b)) := by
  rcases c1_c2_turn a with ⟨ha1, ha2⟩
  rcases q1_q2_turn b with ⟨hb1, hb2⟩
  have hp : eval (.seq (turn a) (mirror (turn b))) ![] ![] = eval (.seq a (mirror b)) ![] ![] := by
    rw [eval_pair, eval_pair, ha1, ha2, hb1, hb2]
    calc (-Ai ^ 3) * c2 a * ((-A ^ 3) * q2 b) + (-Ai ^ 3) * c1 a * ((-A ^ 3) * q1 b)
        = ((-Ai ^ 3) * (-A ^ 3)) * (c1 a * q1 b + c2 a * q2 b) := by ring
      _ = c1 a * q1 b + c2 a * q2 b := by rw [hCurlUnit, one_mul]
  unfold invI; rw [hp]

private lemma invI_turn2 (a b : T) :
    invI (.seq (turn (turn a)) (mirror b)) = invI (.seq a (mirror b)) := by
  rcases c1_c2_turn (turn a) with ⟨h1, h2⟩
  rcases c1_c2_turn a with ⟨h3, h4⟩
  have hp : eval (.seq (turn (turn a)) (mirror b)) ![] ![] =
      (-Ai ^ 3) ^ 2 * eval (.seq a (mirror b)) ![] ![] := by
    rw [eval_pair, eval_pair, h1, h2, h3, h4]; ring
  unfold invI
  rw [hp, star_mul]
  have hu : (-Ai ^ 3) ^ 2 * star ((-Ai ^ 3) ^ 2) = 1 := by
    simpa using hCurlZpow_mul_star 2
  calc (-Ai ^ 3) ^ 2 * eval (.seq a (mirror b)) ![] ![] *
        (star (eval (.seq a (mirror b)) ![] ![]) * star ((-Ai ^ 3) ^ 2))
      = ((-Ai ^ 3) ^ 2 * star ((-Ai ^ 3) ^ 2)) *
        (eval (.seq a (mirror b)) ![] ![] * star (eval (.seq a (mirror b)) ![] ![])) := by ring
    _ = eval (.seq a (mirror b)) ![] ![] * star (eval (.seq a (mirror b)) ![] ![]) := by
        rw [hu, one_mul]

private lemma invI_turn_pair (a b : T) :
    invI (.seq (turn a) (mirror b)) =
      (c2 a * q1 b + c1 a * q2 b) * (star (c2 a) * star (q1 b) + star (c1 a) * star (q2 b)) := by
  rcases c1_c2_turn a with ⟨h1, h2⟩
  unfold invI
  rw [eval_pair, h1, h2]
  have hfac : (-Ai ^ 3) * c2 a * q1 b + (-Ai ^ 3) * c1 a * q2 b =
      (-Ai ^ 3) * (c2 a * q1 b + c1 a * q2 b) := by ring
  rw [hfac, star_mul, star_add, star_mul, star_mul, hCurlUnit_star]
  calc (-Ai ^ 3) * (c2 a * q1 b + c1 a * q2 b) *
        ((star (q1 b) * star (c2 a) + star (q2 b) * star (c1 a)) * (-A ^ 3))
      = ((-Ai ^ 3) * (-A ^ 3)) *
        ((c2 a * q1 b + c1 a * q2 b) * (star (c2 a) * star (q1 b) + star (c1 a) * star (q2 b))) := by ring
    _ = (c2 a * q1 b + c1 a * q2 b) * (star (c2 a) * star (q1 b) + star (c1 a) * star (q2 b)) := by
        rw [hCurlUnit, one_mul]

private lemma block_pos_rankTwo : rankTwo (block invI 1) := by
  constructor
  · refine ⟨
      fun x => c1 x * star (c1 x) + c2 x * star (c2 x),
      fun y => q1 y * star (q1 y) + q2 y * star (q2 y),
      fun x => c1 x * star (c2 x) + c2 x * star (c1 x),
      fun y => q1 y * star (q2 y) + q2 y * star (q1 y),
      fun x y => ?_⟩
    unfold block; rw [invI_pair, invI_turn_pair]; ring
  · refine ⟨tE1, tP1, tE1, tP1, ?_⟩
    have hformula : ∀ x y, block invI 1 x y =
        (c1 x * star (c1 x) + c2 x * star (c2 x)) * (q1 y * star (q1 y) + q2 y * star (q2 y)) +
        (c1 x * star (c2 x) + c2 x * star (c1 x)) * (q1 y * star (q2 y) + q2 y * star (q1 y)) := by
      intro x y; unfold block; rw [invI_pair, invI_turn_pair]; ring
    rw [hformula, hformula, hformula, hformula]
    rcases c1_c2_tP1 with ⟨hp1, hp2⟩
    simp only [q1, q2, c1_tE1, c2_tE1, hp1, hp2, star_add, star_mul, star_one, star_zero,
      star_pow, hstarA, hstarAi, hstarDVal, A, Ai, dVal]
    intro heq
    have hre := congrArg Complex.re heq
    simp [pow_succ] at hre
    norm_num at hre

private lemma block_neg_rankTwo : rankTwo (block invI (-1)) := by
  constructor
  · refine ⟨
      fun x => c1 x * star (c1 x) - c2 x * star (c2 x),
      fun y => q1 y * star (q1 y) - q2 y * star (q2 y),
      fun x => c1 x * star (c2 x) - c2 x * star (c1 x),
      fun y => q1 y * star (q2 y) - q2 y * star (q1 y),
      fun x y => ?_⟩
    unfold block; rw [invI_pair, invI_turn_pair]; ring
  · refine ⟨tE1, tP1, tE1, tP1, ?_⟩
    have hformula : ∀ x y, block invI (-1) x y =
        (c1 x * star (c1 x) - c2 x * star (c2 x)) * (q1 y * star (q1 y) - q2 y * star (q2 y)) +
        (c1 x * star (c2 x) - c2 x * star (c1 x)) * (q1 y * star (q2 y) - q2 y * star (q1 y)) := by
      intro x y; unfold block; rw [invI_pair, invI_turn_pair]; ring
    rw [hformula, hformula, hformula, hformula]
    rcases c1_c2_tP1 with ⟨hp1, hp2⟩
    simp only [q1, q2, c1_tE1, c2_tE1, hp1, hp2, star_add, star_mul, star_one, star_zero,
      star_pow, hstarA, hstarAi, hstarDVal, A, Ai, dVal]
    intro heq
    have hre := congrArg Complex.re heq
    simp [pow_succ] at hre
    norm_num at hre

end Mo67594

theorem OMA.solution : type_of% @OMA.S_mo_67594.main :=
  ⟨Mo67594.invI, Mo67594.invI_invariant, Mo67594.invI_turn_turn_mirror,
    Mo67594.invI_turn2, Mo67594.block_pos_rankTwo, Mo67594.block_neg_rankTwo⟩
