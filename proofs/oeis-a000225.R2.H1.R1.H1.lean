import OMAReductions.R_oeis_a000225_R2_H1_R1
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix

private def lucasIter (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % p
  | n + 1, x => let y := lucasIter p n x; (y * y + p - 2) % p

private lemma lucas_prime {p j s : ℕ} (hp3 : 3 ≤ p) (hodd : p % 2 = 1) (hj : 2 ≤ j)
    (hlt : p < (2 ^ j - 1) ^ 2) (hluc : lucasIter p (j - 2) s = 0) : p.Prime := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime hp1
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hq2 : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hq_odd : q % 2 = 1 := by
    have := hq.two_le
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have : 2 ∣ p := dvd_trans (Nat.dvd_of_mod_eq_zero h) hqp; omega
    · exact h
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h2q : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) h2q
    have := hq.two_le; omega
  have hunit : ∀ x : ZMod q, x ≠ 0 → IsUnit x := fun x hx => by
    have hval : x.val ≠ 0 := fun h => hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
    have hndvd : ¬ q ∣ x.val := fun hd =>
      Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hval) hd) (ZMod.val_lt x)
    have hcop : x.val.Coprime q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
    simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val q).mpr hcop
  have hflt : ∀ x : ZMod q, x ≠ 0 → x ^ (q - 1) = 1 := fun x hx => by
    obtain ⟨u, rfl⟩ := hunit x hx
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      have heq : Fintype.card (ZMod q)ˣ = Fintype.card {x : ZMod q // x ≠ 0} :=
        Fintype.card_of_bijective
          (f := fun u : (ZMod q)ˣ => (⟨u.1, Units.ne_zero u⟩ : {x : ZMod q // x ≠ 0}))
          ⟨fun a b h => Units.ext (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => let ⟨u, hu⟩ := hunit x hx; ⟨u, Subtype.ext hu⟩⟩
      rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
    have hu : u ^ (q - 1) = 1 := hcard ▸ pow_card_eq_one
    exact congrArg Units.val hu
  have hfrob : ∀ x : ZMod q, x ^ q = x := fun x => by
    by_cases hx : x = 0
    · rw [hx, zero_pow hq.ne_zero]
    · calc x ^ q = x ^ (q - 1 + 1) := congrArg (x ^ ·) (by have := hq.two_le; omega)
        _ = x ^ (q - 1) * x := pow_succ x (q - 1)
        _ = x := by rw [hflt x hx, one_mul]
  have hsmul_cancel : ∀ (c : ZMod q) (A B : Matrix (Fin 2) (Fin 2) (ZMod q)),
      c ≠ 0 → c • A = c • B → A = B := fun c A B hc h => by
    obtain ⟨u, rfl⟩ := hunit c hc
    have := congrArg ((↑u⁻¹ : ZMod q) • ·) h
    simpa [smul_smul] using this
  have hsq1 : ∀ x : ZMod q, x ^ 2 = 1 → x = 1 ∨ x = -1 := fun x hx => by
    by_cases h1 : x - 1 = 0
    · left; exact sub_eq_zero.mp h1
    · right
      obtain ⟨u, hu⟩ := hunit (x - 1) h1
      have hprod : (x - 1) * (x + 1) = 0 := by linear_combination hx
      rw [← hu] at hprod
      have h0 : x + 1 = 0 := by
        have := congrArg ((↑u⁻¹ : ZMod q) * ·) hprod
        simpa [← mul_assoc] using this
      exact eq_neg_of_add_eq_zero_left h0
  let S : ZMod q := s
  let M : Matrix (Fin 2) (Fin 2) (ZMod q) := Matrix.of ![![0, -1], ![1, S]]
  let N : Matrix (Fin 2) (Fin 2) (ZMod q) := Matrix.of ![![S, 1], ![-1, 0]]
  have hMN : M * N = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
  have hNM : N * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
  have hMaddN : M + N = S • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, N]
  have hmod : ∀ n : ℕ, ((n % p : ℕ) : ZMod q) = (n : ZMod q) := fun n => by
    have h1 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    have hp0 : (p : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff p q).mpr hqp
    have h2 : (n : ZMod q) = (p : ZMod q) * ((n / p : ℕ) : ZMod q) + ((n % p : ℕ) : ZMod q) := by
      have := congrArg ((↑) : ℕ → ZMod q) h1
      simpa [Nat.cast_add, Nat.cast_mul] using this
    rw [hp0, zero_mul, zero_add] at h2; exact h2.symm
  have hcomm : Commute M N := hMN.trans hNM.symm
  have hiter : ∀ n : ℕ, (lucasIter p n s : ZMod q) • (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) =
      M ^ (2 ^ n) + N ^ (2 ^ n) := by
    intro n; induction n with
    | zero => simp [lucasIter, hmod, S, hMaddN]
    | succ n ih =>
      simp only [lucasIter]
      rw [hmod]
      have hge : 2 ≤ lucasIter p n s * lucasIter p n s + p := by omega
      have hp0 : (p : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff p q).mpr hqp
      have hcast : ((lucasIter p n s * lucasIter p n s + p - 2 : ℕ) : ZMod q) =
          (lucasIter p n s : ZMod q) * (lucasIter p n s : ZMod q) - 2 := by
        rw [Nat.cast_sub hge]; push_cast; rw [hp0, add_zero]
      rw [hcast, sub_smul]
      have hsq_smul : ((lucasIter p n s : ZMod q) * (lucasIter p n s : ZMod q)) •
          (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) =
          ((lucasIter p n s : ZMod q) • 1) * ((lucasIter p n s : ZMod q) • 1) := by
        rw [smul_mul_smul_comm, mul_one]
      rw [hsq_smul, ih]
      have hpow_mul : M ^ (2 ^ n) * N ^ (2 ^ n) = 1 := by
        rw [← hcomm.mul_pow, hMN, one_pow]
      have hpow_mul' : N ^ (2 ^ n) * M ^ (2 ^ n) = 1 := by
        rw [← hcomm.symm.mul_pow, hNM, one_pow]
      rw [pow_succ, pow_mul, pow_mul, add_mul, mul_add, mul_add, hpow_mul, hpow_mul', ← sq, ← sq]
      rw [show (2 : ZMod q) • (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) = 1 + 1 by
        rw [two_smul]]
      ext i j; simp; ring
  have h0 : M ^ (2 ^ (j - 2)) + N ^ (2 ^ (j - 2)) = 0 := by
    rw [← hiter, hluc, Nat.cast_zero, zero_smul]
  have hneg : M ^ (2 ^ (j - 1)) = -1 := by
    have hpow_mul : N ^ (2 ^ (j - 2)) * M ^ (2 ^ (j - 2)) = 1 := by
      rw [← hcomm.symm.mul_pow, hNM, one_pow]
    have h1 := congrArg (· * M ^ (2 ^ (j - 2))) h0
    simp only [add_mul, zero_mul, hpow_mul, ← pow_add] at h1
    rw [show 2 ^ (j - 2) + 2 ^ (j - 2) = 2 ^ (j - 1) by
      rw [← two_mul, ← pow_succ', show j - 2 + 1 = j - 1 by omega]] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hone : M ^ (2 ^ j) = 1 := by
    rw [show j = (j - 1) + 1 by omega, pow_succ, pow_mul, hneg]; simp
  have hneg_ne : (-1 : Matrix (Fin 2) (Fin 2) (ZMod q)) ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
    exact h2ne (by linear_combination -h00)
  have hord : orderOf M = 2 ^ j := by
    have hj1 : j - 1 + 1 = j := by omega
    rw [← hj1]
    exact orderOf_eq_prime_pow (by rw [hneg]; exact hneg_ne) (by rw [hj1]; exact hone)
  let D : ZMod q := S ^ 2 - 4
  have hTsq : ((2 : ZMod q) • M - S • 1) ^ 2 = D • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, D, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hTq1 : ((2 : ZMod q) • M - S • 1) ^ q = D ^ ((q - 1) / 2) • ((2 : ZMod q) • M - S • 1) := by
    have hq_eq : q = 2 * ((q - 1) / 2) + 1 := by omega
    calc ((2 : ZMod q) • M - S • 1) ^ q
        = ((2 : ZMod q) • M - S • 1) ^ (2 * ((q - 1) / 2) + 1) :=
          congrArg (((2 : ZMod q) • M - S • 1) ^ ·) hq_eq
      _ = (((2 : ZMod q) • M - S • 1) ^ 2) ^ ((q - 1) / 2) * ((2 : ZMod q) • M - S • 1) := by
          rw [pow_succ, pow_mul]
      _ = D ^ ((q - 1) / 2) • ((2 : ZMod q) • M - S • 1) := by
          rw [hTsq, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have hTq2 : ((2 : ZMod q) • M - S • 1) ^ q = (2 : ZMod q) • M ^ q - S • 1 := by
    have hc : Commute ((2 : ZMod q) • M) (-(S • (1 : Matrix (Fin 2) (Fin 2) (ZMod q)))) := by
      simp only [Commute, SemiconjBy, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_neg]; rw [smul_comm]
    rw [sub_eq_add_neg, Commute.add_pow hc q, Finset.sum_range_succ]
    have hqpos : 0 < q := hq.pos
    have hsum0 : ∑ k ∈ Finset.range q,
        ((2 : ZMod q) • M) ^ k * (-(S • (1 : Matrix (Fin 2) (Fin 2) (ZMod q)))) ^ (q - k) *
          (q.choose k : Matrix (Fin 2) (Fin 2) (ZMod q)) =
        (-(S • (1 : Matrix (Fin 2) (Fin 2) (ZMod q)))) ^ q := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hkne
        have hlt_k : k < q := Finset.mem_range.mp hk
        have hndvd_fac : ∀ m, m < q → ¬ q ∣ m.factorial := by
          intro m; induction m with
          | zero => intro _ h; exact hq.ne_one (Nat.dvd_one.mp (by simpa using h))
          | succ m ih =>
            intro hm h
            rw [Nat.factorial_succ] at h
            rcases hq.dvd_mul.mp h with h1 | h1
            · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
            · exact ih (by omega) h1
        have hdvd_c : q ∣ q.choose k := by
          have hfac := Nat.choose_mul_factorial_mul_factorial hlt_k.le
          have hqfac : q ∣ q.factorial := by
            rw [← Nat.mul_factorial_pred hq.ne_zero]; exact dvd_mul_right q _
          rw [← hfac] at hqfac
          rcases hq.dvd_mul.mp hqfac with h1 | h1
          · rcases hq.dvd_mul.mp h1 with h2 | h2
            · exact h2
            · exact absurd h2 (hndvd_fac k hlt_k)
          · exact absurd h1 (hndvd_fac (q - k) (by omega))
        have hzero : (q.choose k : Matrix (Fin 2) (Fin 2) (ZMod q)) = 0 := by
          ext i j
          have hz : (q.choose k : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd_c
          simp [Matrix.natCast_apply, hz]
        rw [hzero, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hqpos) h
    rw [hsum0, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, mul_one,
      smul_pow, hfrob, Odd.neg_pow ⟨(q - 1) / 2, by omega⟩, smul_pow, hfrob, one_pow,
      add_comm, ← sub_eq_add_neg]
  have hMq : (2 : ZMod q) • M ^ q - S • 1 = D ^ ((q - 1) / 2) • ((2 : ZMod q) • M - S • 1) :=
    hTq2.symm.trans hTq1
  have hbound : 2 ^ j - 1 ≤ q := by
    by_cases hD : D = 0
    · rw [hD, zero_pow (by have := hq.two_le; omega), zero_smul] at hMq
      have h2Mq : (2 : ZMod q) • M ^ q = S • 1 := sub_eq_zero.mp hMq
      have hsq : ((2 : ZMod q) • M ^ q) ^ 2 = (S • (1 : Matrix (Fin 2) (Fin 2) (ZMod q))) ^ 2 :=
        congrArg (· ^ 2) h2Mq
      rw [smul_pow, smul_pow, one_pow, ← pow_mul] at hsq
      have hS2 : S ^ 2 = (2 : ZMod q) ^ 2 := by
        have : S ^ 2 - 4 = 0 := hD
        linear_combination this
      rw [hS2] at hsq
      have h4ne : (2 : ZMod q) ^ 2 ≠ 0 := by
        obtain ⟨u, hu⟩ := hunit 2 h2ne
        rw [← hu, ← Units.val_pow_eq_pow_val]
        exact Units.ne_zero (u ^ 2)
      have hM2q : M ^ (q * 2) = 1 := hsmul_cancel ((2 : ZMod q) ^ 2) _ _ h4ne hsq
      have hdvd : 2 ^ j ∣ q * 2 := hord ▸ orderOf_dvd_of_pow_eq_one hM2q
      have h4 : 4 ∣ q * 2 := dvd_trans (show 4 ∣ 2 ^ j from by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow 2 hj) hdvd
      omega
    · have hD2 : (D ^ ((q - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, show (q - 1) / 2 * 2 = q - 1 by omega]
        exact hflt D hD
      rcases hsq1 _ hD2 with h1 | h1
      · rw [h1, one_smul] at hMq
        have h2eq : (2 : ZMod q) • M ^ q = (2 : ZMod q) • M := sub_left_inj.mp hMq
        have hMeq : M ^ q = M := hsmul_cancel 2 _ _ h2ne h2eq
        have hMq1 : M ^ (q - 1) = 1 := by
          have h1' : M ^ (q - 1 + 1) = M := (congrArg (M ^ ·) (by have := hq.two_le; omega)).symm.trans hMeq
          have h2' := congrArg (· * N) h1'
          rw [pow_succ, mul_assoc, hMN, mul_one] at h2'
          exact h2'
        have hdvd : 2 ^ j ∣ q - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hMq1
        have := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
        omega
      · rw [h1, neg_one_smul, neg_sub] at hMq
        have h2eq : (2 : ZMod q) • M ^ q = (2 : ZMod q) • N := by
          have h1' : (2 : ZMod q) • M ^ q = (2 : ZMod q) • (S • 1 - M) := by
            ext i j
            have hij := congrFun (congrFun hMq i) j
            simp at hij ⊢; linear_combination hij
          rw [h1']; congr 1
          exact (eq_sub_of_add_eq' hMaddN).symm
        have hMeq : M ^ q = N := hsmul_cancel 2 _ _ h2ne h2eq
        have hMq1 : M ^ (q + 1) = 1 := by
          rw [pow_succ, hMeq, hNM]
        have hdvd : 2 ^ j ∣ q + 1 := hord ▸ orderOf_dvd_of_pow_eq_one hMq1
        have := Nat.le_of_dvd (by positivity) hdvd
        omega
  have : (2 ^ j - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hbound 2
  omega

private def checkWitness (L j k s : ℕ) : Bool :=
  let p := 2 ^ L - 2 ^ j - 2 ^ k - 1
  decide (j < k) && decide (k < L) && decide (2 ≤ j) && decide (3 ≤ p) &&
    (p % 2 == 1) && decide (p < (2 ^ j - 1) ^ 2) && (lucasIter p (j - 2) s == 0)

private def witnesses : List (ℕ × ℕ × ℕ) := [
  (12, 15, 316383),
  (11, 14, 1497979),
  (13, 20, 5022387),
  (13, 24, 15009516),
  (14, 18, 63399149),
  (15, 26, 245241086),
  (16, 26, 189912163),
  (18, 19, 2383396764),
  (18, 24, 26188130470),
  (19, 36, 35278660926),
  (20, 25, 370787999055),
  (22, 34, 917204485414),
  (22, 29, 8442903267602),
  (24, 34, 25242663266381),
  (24, 27, 35022826699242),
  (25, 32, 560796705276649),
  (26, 30, 1814677955465673),
  (27, 32, 7560694156184944),
  (28, 30, 10502539945171424),
  (29, 44, 24956990701867074),
  (30, 44, 419104825932603714),
  (31, 34, 1419918346029324303),
  (32, 46, 166127590969414495),
  (34, 43, 22686988297496823948),
  (34, 36, 24729874584226856332),
  (36, 42, 102979750128224798848),
  (37, 70, 36153023257681836903),
  (38, 51, 8461043522268758219331),
  (38, 42, 34007955960019817409990),
  (39, 68, 108979369343775213244182),
  (40, 45, 278010730846132263603074),
  (42, 51, 1200361204097811799823291),
  (42, 53, 7137525661957211847330890),
  (43, 58, 10951609531278638109806761),
  (44, 69, 144567184912456538545697794),
  (45, 68, 316386131572319009600478138),
  (46, 54, 1923771729983747511720341338),
  (47, 50, 4291954196449072691260816614),
  (48, 50, 38390851549172284736793286222),
  (51, 58, 36790336116184982247840185532),
  (50, 61, 259473831668752839421609071467),
  (52, 86, 654286445348624084906808230302),
  (52, 57, 42927029470303042354050295379),
  (53, 56, 187575653530836997126561402351),
  (54, 86, 82423462326143646279518669306563),
  (55, 84, 226066560670454824330806114400354),
  (56, 82, 1024834029404568354540837672118049),
  (58, 59, 773261799273487883569052786757215),
  (58, 66, 16602073451676549936061863123069381),
  (60, 95, 34811152661424479328098385925011857),
  (61, 64, 513080082389084131272493018239618206),
  (61, 80, 856469461853841970001644492133260108),
  (62, 90, 585886688794453088062960877845264220),
  (63, 68, 4585040950370456503835263727559524383),
  (64, 82, 161386193419735113154559476122683253028),
  (66, 116, 448214812667959235990895268005551595311)
]

private def checkAll : Bool :=
  (List.range 56).all fun i =>
    let (j, k, s) := witnesses.getD i (0, 0, 0)
    checkWitness (19 + 2 * i) j k s

private lemma hcheckAll : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a000225_R2_H1_R1.H1 := by
  intro L h19 h129 hodd
  obtain ⟨m, rfl⟩ := hodd
  set i := m - 9
  have hi : i < 56 := by omega
  have hL : 19 + 2 * i = 2 * m + 1 := by omega
  have hrow := List.all_eq_true.mp hcheckAll i (List.mem_range.mpr hi)
  dsimp only at hrow
  rw [hL] at hrow
  rcases hget : witnesses.getD i (0, 0, 0) with ⟨j, k, s⟩
  rw [hget] at hrow
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
  rcases hrow with ⟨⟨⟨⟨⟨⟨hjk, hkL⟩, hj⟩, hp3⟩, hpodd⟩, hlt⟩, hluc⟩
  exact ⟨j, k, hjk, hkL, lucas_prime hp3 hpodd hj hlt hluc⟩

