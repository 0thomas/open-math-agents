import OMAReductions.R_OeisA196697_conjecture_2_R2_H2_R1

-- Step OeisA196697.conjecture_2.R2.H2.R1.H1: hypothesis H1 of reduction OeisA196697.conjecture_2.R2.H2.R1

private def sqMod : ℕ → ℕ → ℕ → ℕ
  | 0, x, m => x % m
  | k + 1, x, m => sqMod k ((x * x) % m) m

private theorem sqMod_eq (d x m : ℕ) : sqMod d x m = x ^ (2 ^ d) % m := by
  induction d generalizing x with
  | zero => simp [sqMod]
  | succ d ih =>
    unfold sqMod
    rw [ih]
    have hpow : x ^ (2 ^ (d + 1)) = (x * x) ^ (2 ^ d) := by
      rw [pow_succ', pow_mul]
      ring
    rw [hpow, ← Nat.pow_mod]

private theorem pow_sqN {a k k' p b c : ℕ} (d : ℕ) (hk : k + d = k')
    (h : a ^ (2 ^ k) % p = b) (hc : sqMod d b p = c) : a ^ (2 ^ k') % p = c := by
  rw [← hk, pow_add, pow_mul, Nat.pow_mod, h, ← sqMod_eq, hc]

private theorem pow_sq10 {a k k' p b c : ℕ} (hk : k + 10 = k')
    (h : a ^ (2 ^ k) % p = b) (hc : sqMod 10 b p = c) : a ^ (2 ^ k') % p = c :=
  pow_sqN 10 hk h hc

private theorem combine_pow {a e1 e2 p r s c : ℕ} (hr : a ^ e1 % p = r)
    (hs : r ^ e2 % p = s) (hc : r * s % p = c) : a ^ (e1 * (e2 + 1)) % p = c := by
  have he : a ^ (e1 * (e2 + 1)) = a ^ e1 * (a ^ e1) ^ e2 := by
    rw [mul_add, mul_one, pow_add, pow_mul, mul_comm]
  rw [he, Nat.mul_mod, hr, Nat.pow_mod, hr, hs, hc]

private theorem pow_two_dvd_of_dvd_mul_odd {d k m : ℕ} (hk : 1 ≤ k)
    (hd : d ∣ 2 ^ k * m) (hnd : ¬ d ∣ 2 ^ (k - 1) * m) : 2 ^ k ∣ d := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    by_cases h2 : 2 ∣ d
    · rcases h2 with ⟨d', rfl⟩
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨d', by ring⟩
      · have hd' : d' ∣ 2 ^ k * m := by
          have hmul : 2 * d' ∣ 2 * (2 ^ k * m) := by
            simpa [pow_succ, mul_left_comm, mul_comm] using hd
          exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hmul
        have hnd' : ¬ d' ∣ 2 ^ (k - 1) * m := by
          intro h
          apply hnd
          have hmul : 2 * d' ∣ 2 * (2 ^ (k - 1) * m) := Nat.mul_dvd_mul_left 2 h
          have heq : 2 * (2 ^ (k - 1) * m) = 2 ^ k * m := by
            cases k with
            | zero => omega
            | succ j => simp [pow_succ, mul_left_comm, mul_comm]
          simpa [heq] using hmul
        rcases ih (by omega) hd' hnd' with ⟨c, rfl⟩
        exact ⟨c, by ring⟩
    · have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
      have hcop_pow : Nat.Coprime d (2 ^ (k + 1)) := hcop.pow_right (k + 1)
      have hdm : d ∣ m := hcop_pow.dvd_of_dvd_mul_left hd
      exact False.elim (hnd (dvd_mul_of_dvd_right hdm _))

private theorem proth_prime {p k m a : ℕ} (hm : Odd m)
    (hp : p = 2 ^ (k + 1) * m + 1) (hlt : m < 2 ^ (k + 1))
    (hpow : a ^ (2 ^ k * m) % p = p - 1) : p.Prime := by
  have hp_gt : 1 < p := by
    have h2k : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hm1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
    nlinarith
  by_contra hnp
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_sq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hp_sub : p - 1 = 2 ^ (k + 1) * m := by omega
  have h2_mul : 2 * (2 ^ k * m) = 2 ^ (k + 1) * m := by
    simp [pow_succ, mul_left_comm, mul_comm]
  have : Fact q.Prime := ⟨hq_prime⟩
  let x : ZMod q := (a : ZMod q)
  have hpow_neg1 : x ^ (2 ^ k * m) = (-1 : ZMod q) := by
    have hdiv : p ∣ a ^ (2 ^ k * m) + 1 := by
      have hdm : a ^ (2 ^ k * m) = p * (a ^ (2 ^ k * m) / p) + a ^ (2 ^ k * m) % p :=
        (Nat.div_add_mod _ _).symm
      refine ⟨a ^ (2 ^ k * m) / p + 1, ?_⟩
      rw [Nat.mul_add, mul_one]
      omega
    have hq_div : q ∣ a ^ (2 ^ k * m) + 1 := dvd_trans hq_dvd hdiv
    have hzero : ((a ^ (2 ^ k * m) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hq_div
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2eq : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        calc (1 : ZMod q) + 1 = 1 + (-1) := by congr 1; exact h.symm
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2eq)
    have hle2 : q ≤ 2 := Nat.le_of_dvd (by omega) hq2
    have hge2 : 2 ≤ q := hq_prime.two_le
    have hq_eq2 : q = 2 := by omega
    rw [hq_eq2] at hq_dvd
    omega
  have hpow_one : x ^ (2 ^ (k + 1) * m) = 1 := by
    rw [← h2_mul, pow_mul', hpow_neg1]
    simp
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    have hne : 2 ^ (k + 1) * m ≠ 0 := by
      have : 0 < 2 ^ (k + 1) := by positivity
      have : 0 < m := by rcases hm with ⟨t, rfl⟩; omega
      positivity
    rw [hx0, zero_pow hne] at hpow_one
    exact zero_ne_one hpow_one
  have hd_dvd_pm1 : orderOf x ∣ 2 ^ (k + 1) * m := orderOf_dvd_of_pow_eq_one hpow_one
  have hd_ndvd_half : ¬ orderOf x ∣ 2 ^ k * m := by
    intro hdvd
    have : x ^ (2 ^ k * m) = 1 := by
      rcases hdvd with ⟨c, hc⟩
      rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hneg1_ne1 (hpow_neg1.symm.trans this)
  have h2k_dvd_d : 2 ^ (k + 1) ∣ orderOf x :=
    pow_two_dvd_of_dvd_mul_odd (by omega) hd_dvd_pm1 hd_ndvd_half
  have hd_dvd_qm1 : orderOf x ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx_ne0)
  have h2k_dvd_qm1 : 2 ^ (k + 1) ∣ q - 1 := dvd_trans h2k_dvd_d hd_dvd_qm1
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have h2k_le_qm1 : 2 ^ (k + 1) ≤ q - 1 := Nat.le_of_dvd (by omega) h2k_dvd_qm1
  have h2k_lt_q : 2 ^ (k + 1) < q := by omega
  have hp_lt_sq : p < (2 ^ (k + 1)) ^ 2 := by
    have hmul : 2 ^ (k + 1) * (m + 1) ≤ 2 ^ (k + 1) * 2 ^ (k + 1) :=
      Nat.mul_le_mul_left (2 ^ (k + 1)) (by omega)
    have : (2 ^ (k + 1)) ^ 2 = 2 ^ (k + 1) * 2 ^ (k + 1) := by ring
    nlinarith
  have hsq_lt : (2 ^ (k + 1)) ^ 2 < q ^ 2 := by nlinarith
  omega

private theorem p85_prime : (2 ^ 85 + 2 ^ 52 + 1).Prime := by
  have hp_val : 2 ^ 85 + 2 ^ 52 + 1 = 38685626232171733217968129 := by norm_num
  have hpow : 7 ^ (2 ^ 51 * (2 ^ 33 + 1)) % 38685626232171733217968129 = 38685626232171733217968128 := by
    have h0 : 7 ^ (2 ^ 0) % 38685626232171733217968129 = 7 := by norm_num
    have h1 := pow_sq10 (k' := 10) (c := 29790875778894743827898094) (by norm_num) h0 (by norm_num [sqMod])
    have h2 := pow_sq10 (k' := 20) (c := 32639013100603239784859213) (by norm_num) h1 (by norm_num [sqMod])
    have h3 := pow_sq10 (k' := 30) (c := 16047133989659839455934752) (by norm_num) h2 (by norm_num [sqMod])
    have h4 := pow_sq10 (k' := 40) (c := 13059025249393169210214774) (by norm_num) h3 (by norm_num [sqMod])
    have h5 := pow_sq10 (k' := 50) (c := 5314835034107653121884005) (by norm_num) h4 (by norm_num [sqMod])
    have h6 := pow_sqN 1 (k' := 51) (c := 26486288934859496700460772) (by norm_num) h5 (by norm_num [sqMod])
    have hs0 : (26486288934859496700460772) ^ (2 ^ 0) % 38685626232171733217968129 = 26486288934859496700460772 := by norm_num
    have hs1 := pow_sq10 (k' := 10) (c := 18220822887750954516933571) (by norm_num) hs0 (by norm_num [sqMod])
    have hs2 := pow_sq10 (k' := 20) (c := 802728865320330091002304) (by norm_num) hs1 (by norm_num [sqMod])
    have hs3 := pow_sq10 (k' := 30) (c := 14488216849143653134048633) (by norm_num) hs2 (by norm_num [sqMod])
    have hs4 := pow_sqN 3 (k' := 33) (c := 17126933130241058767883110) (by norm_num) hs3 (by norm_num [sqMod])
    exact combine_pow h6 hs4 (by norm_num)
  rw [hp_val]
  exact proth_prime (k := 51) (m := 2 ^ 33 + 1) (a := 7)
    ⟨2 ^ 32, by ring⟩ (by rw [← hp_val]; ring) (by norm_num) hpow

private theorem p205_prime : (2 ^ 205 + 2 ^ 138 + 1).Prime := by
  have hp_val : 2 ^ 205 + 2 ^ 138 + 1 = 51422017416287688817691236098644244267296991399059501378174977 := by norm_num
  have hpow : 5 ^ (2 ^ 137 * (2 ^ 67 + 1)) % 51422017416287688817691236098644244267296991399059501378174977 = 51422017416287688817691236098644244267296991399059501378174976 := by
    have h0 : 5 ^ (2 ^ 0) % 51422017416287688817691236098644244267296991399059501378174977 = 5 := by norm_num
    have h1 := pow_sq10 (k' := 10) (c := 3588462569439290248248664675981075489677981830197148839712170) (by norm_num) h0 (by norm_num [sqMod])
    have h2 := pow_sq10 (k' := 20) (c := 16633515413256102670585405150713677892007274386418692554429132) (by norm_num) h1 (by norm_num [sqMod])
    have h3 := pow_sq10 (k' := 30) (c := 48747014260157978275594520417707837374045940547043504965773272) (by norm_num) h2 (by norm_num [sqMod])
    have h4 := pow_sq10 (k' := 40) (c := 32639252575362394072735797967635239246277612991368357483387590) (by norm_num) h3 (by norm_num [sqMod])
    have h5 := pow_sq10 (k' := 50) (c := 18921905672399387405969374824382756070698352072769152037231188) (by norm_num) h4 (by norm_num [sqMod])
    have h6 := pow_sq10 (k' := 60) (c := 11461860817926670382780208373026361218053194151864142302862983) (by norm_num) h5 (by norm_num [sqMod])
    have h7 := pow_sq10 (k' := 70) (c := 22119782076997080062857870679139801795107391237948183272060589) (by norm_num) h6 (by norm_num [sqMod])
    have h8 := pow_sq10 (k' := 80) (c := 27761021071126773484939870800500195582955613254198023045974387) (by norm_num) h7 (by norm_num [sqMod])
    have h9 := pow_sq10 (k' := 90) (c := 3526953622779658844138119175243908207761961434097905139432349) (by norm_num) h8 (by norm_num [sqMod])
    have h10 := pow_sq10 (k' := 100) (c := 37878461306013743049461558426508871911757374638448539840990981) (by norm_num) h9 (by norm_num [sqMod])
    have h11 := pow_sq10 (k' := 110) (c := 16079381670275396334985275970149235487054470730969015265210792) (by norm_num) h10 (by norm_num [sqMod])
    have h12 := pow_sq10 (k' := 120) (c := 33368373398392754659210556729528091821012798205164822693412074) (by norm_num) h11 (by norm_num [sqMod])
    have h13 := pow_sq10 (k' := 130) (c := 22355731911183035707454287498635343725137088325151074203396314) (by norm_num) h12 (by norm_num [sqMod])
    have h14 := pow_sqN 7 (k' := 137) (c := 45697782788897787215646244090892133929936986073708365374129012) (by norm_num) h13 (by norm_num [sqMod])
    have hs0 : (45697782788897787215646244090892133929936986073708365374129012) ^ (2 ^ 0) % 51422017416287688817691236098644244267296991399059501378174977 = 45697782788897787215646244090892133929936986073708365374129012 := by norm_num
    have hs1 := pow_sq10 (k' := 10) (c := 32302586674547638057238780729563045232815585741294849582079773) (by norm_num) hs0 (by norm_num [sqMod])
    have hs2 := pow_sq10 (k' := 20) (c := 11896298894483761727717157303687455246703960804347829186701183) (by norm_num) hs1 (by norm_num [sqMod])
    have hs3 := pow_sq10 (k' := 30) (c := 12896888085829600283326885574992412269421014210101840382375823) (by norm_num) hs2 (by norm_num [sqMod])
    have hs4 := pow_sq10 (k' := 40) (c := 10767392367241251938467058628945016716655053246711231192504478) (by norm_num) hs3 (by norm_num [sqMod])
    have hs5 := pow_sq10 (k' := 50) (c := 13635241404089598520329730480161457359088272414415481022850903) (by norm_num) hs4 (by norm_num [sqMod])
    have hs6 := pow_sq10 (k' := 60) (c := 49097200460740868446226598843145235241840876798345332736359899) (by norm_num) hs5 (by norm_num [sqMod])
    have hs7 := pow_sqN 7 (k' := 67) (c := 16798846169594951049972808927919130175551971095388102569156325) (by norm_num) hs6 (by norm_num [sqMod])
    exact combine_pow h14 hs7 (by norm_num)
  rw [hp_val]
  exact proth_prime (k := 137) (m := 2 ^ 67 + 1) (a := 5)
    ⟨2 ^ 66, by ring⟩ (by rw [← hp_val]; ring) (by norm_num) hpow

theorem OMA.solution : OMA.R_OeisA196697_conjecture_2_R2_H2_R1.H1 := by
  intro n hle hmod hall
  have hcases : n = 85 ∨ n = 205 := by omega
  rcases hcases with rfl | rfl
  · exact absurd p85_prime ((hall 52 (by omega) (by omega)).1 (by omega) (by decide))
  · exact absurd p205_prime ((hall 138 (by omega) (by omega)).1 (by omega) (by decide))
