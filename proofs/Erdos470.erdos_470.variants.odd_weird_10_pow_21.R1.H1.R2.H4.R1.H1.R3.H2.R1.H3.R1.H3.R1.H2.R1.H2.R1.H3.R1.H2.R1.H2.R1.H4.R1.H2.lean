import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Tactic

/- The proper divisors of 693 cover the interval up to 480 except for
2, 5, 6, 26, 59. For extra factors of 7 or 11 there are two small residue
representatives in every class, so we can avoid the gap at 59. For each
larger prime round the quotient down to a multiple of four. Deleting
the largest prime bounds the excess by the lifted interval.

Parity and the 13 factor in σ(9) leave just 2 and 6. In these cases σ(n)
is divisible by none of 7, 11 and 9. Using these restrictions, compute
lower bounds for the ordered primes for each possible exponent pattern.
With 7 occurring once and 31 and 37 fixed, the next prime is at least 61.
Size and deficiency leave 242 distinct prefix products. For 239, we exclude
both excesses by multipliers modulo the divisor sum. In the three exceptions
the smallest remaining prime p is below 200 by the Euler bound. The residue
of the remaining product then contradicts either coprimality to 3 and 31,
or divisibility by p and by p² or p+1 in the product and divisor sum. -/

namespace OMA.OddWeird693At3137Fixed
open Finset

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem geom_le {p c : ℕ} (cp : c ≤ p) (cp0 : 1 ≤ c) (i : ℕ) :
    geom p i * (c-1) ≤ p^i*c := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, add_mul]
    have h : geom p i * (c-1) ≤ p^(i+1) := ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ cp)
    calc
      _ ≤ p^(i+1)*1 + p^(i+1)*(c-1) := Nat.add_le_add_right (by simpa using h) _
      _ = p^(i+1)*c := by rw [← mul_add, show 1+(c-1)=c by omega]

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r


private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private def core (d e : ℕ) := 3^2*7^(d+1)*11^(e+1)
private def coef (d e : ℕ) := 13*geom 7 (d+1)*geom 11 (e+1)

private def accept (k a x : ℕ) : Bool :=
  x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 &&
  (k*geom x (a+1))%7 != 0 && (k*geom x (a+1))%11 != 0 && (k*geom x (a+1))%9 != 0

private def seek (k a x : ℕ) : ℕ → ℕ
  | 0 => x
  | f+1 => if accept k a x then x else seek k a (x+1) f

private def floorAt (k a x : ℕ) := seek k a x 40

private structure View where
  u : ℕ
  t : ℕ
  s : ℕ
  r : ℕ
  live : Bool

private def scanWith (F : ℕ → ℕ → ℕ → ℕ) (d e a b c h i j l z₁ z₂ z₃ z₄ : ℕ) : View :=
  let k := coef d e
  let u := F k a (max 31 z₁)
  let t := F k b (max 37 z₂)
  let s := F k c (max 61 z₃)
  let r := F k h (max (s+1) z₄)
  let p := F k i (r+1)
  let q := F k j (p+1)
  let w := F k l (q+1)
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)
  ⟨u,t,s,r,decide (n < 10^21 ∧ 2*n < g)⟩

private def scan := scanWith floorAt
private def mult (m : ℕ) :=
  if m < 43374337112799 then
    if m < 5599852682193 then
      if m < 604295113653 then
        if m < 393085171017 then
          if m < 244423627371 then
            match m with
            | 3248637777 => 34398208
            | 3539560563 => 1011712
            | 3830483349 => 40468480
            | 3887714061 => 34398208
            | 4584021057 => 40468480
            | 4994174493 => 52609024
            | 5976635049 => 52609024
            | _ => 0
          else
            match m with
            | 244423627371 => 2586441728
            | 268465295637 => 78570943159
            | 292506963903 => 2586441728
            | 316548632169 => 7377134987
            | 334027845459 => 3527333888
            | 366883043373 => 8335234799
            | 384066564651 => 4052412416
            | _ => 0
        else
          if m < 463488485229 then
            match m with
            | 393085171017 => 68796416
            | 399738241287 => 3527333888
            | 412715305233 => 70545233875
            | 421843603797 => 111352126455
            | 428286828123 => 2023424
            | 432593439201 => 87349456483
            | 459620642943 => 4052412416
            | _ => 0
          else
            match m with
            | 463488485229 => 80936960
            | 470413401381 => 4196581376
            | 494617223331 => 5211834368
            | 497397682089 => 96387141067
            | 509077516563 => 36023632721
            | 543268097757 => 122770750559
            | 554666547897 => 4937154560
            | 591918972183 => 5211834368
            | _ => 0
      else
        if m < 3121940903697 then
          if m < 818390438019 then
            match m with
            | 604295113653 => 105218048
            | 619132175739 => 6516942848
            | 640569846609 => 102142851347
            | 663733977291 => 212279357097
            | 723172840929 => 6418300928
            | 745101742077 => 129499136
            | 782611704567 => 161673176149
            | _ => 0
          else
            match m with
            | 818390438019 => 5489900161
            | 885908370501 => 153780224
            | 891679133961 => 7899447296
            | 921110027607 => 159850496
            | 964967829903 => 76850939981
            | 973046898747 => 314775268057
            | 1011711013929 => 330223892555
            | 1060185426993 => 9380593664
            | _ => 0
        else
          if m < 4447385116713 then
            match m with
            | 3121940903697 => 894353408
            | 3401517701043 => 973266944
            | 3681094498389 => 1052180480
            | 3736093212621 => 33091076096
            | 4043169367083 => 35774136320
            | 4323936881187 => 138495784960
            | 4405244235777 => 38930677760
            | _ => 0
          else
            match m with
            | 4447385116713 => 47125544960
            | 4711155109353 => 4073405440
            | 4799401687773 => 1367834624
            | 4845658410747 => 1386045440
            | 5098373337519 => 162936217600
            | 5174547415191 => 138495784960
            | 5243931704781 => 55441817600
            | 5322280549509 => 47125544960
            | _ => 0
    else
      if m < 11006096250303 then
        if m < 8608728750237 then
          if m < 7159305327867 then
            match m with
            | 5599852682193 => 1512496766257
            | 5759728265907 => 812728335729
            | 6101332026867 => 162936217600
            | 6275524827033 => 55441817600
            | 6518173507461 => 69247892480
            | 6647246250183 => 211817082880
            | 6837024880917 => 72074362880
            | _ => 0
          else
            match m with
            | 7159305327867 => 1946140207769
            | 7292609963793 => 77394703360
            | 7301073750201 => 4591538716041
            | 7800437148273 => 69247892480
            | 7954901250219 => 211817082880
            | 8009915861871 => 1124205990573
            | 8196119162847 => 260697948160
            | 8441568968679 => 1199974394757
            | _ => 0
        else
          if m < 9744992075511 then
            match m with
            | 8608728750237 => 3100446043573
            | 8727221759949 => 77394703360
            | 8841482876457 => 93688325120
            | 9002294818209 => 4997571374689
            | 9444527658027 => 2534643703689
            | 9615919332789 => 101835136000
            | 9711136929879 => 2304135299637
            | _ => 0
          else
            match m with
            | 9744992075511 => 309578813440
            | 9808470473571 => 260697948160
            | 10132210303677 => 321799029760
            | 10519428531843 => 334019246080
            | 10561747463883 => 1485576553641
            | 10580790983301 => 93688325120
            | 10614646128933 => 5624435700397
            | 10703515886217 => 6397175378873
            | _ => 0
      else
        if m < 18862318240227 then
          if m < 12313751250339 then
            match m with
            | 11006096250303 => 1436702510781
            | 11128821153219 => 9744766360299
            | 11450445036723 => 391086741361
            | 11507575594977 => 101835136000
            | 11662039696923 => 309578813440
            | 12074649284313 => 1315709957120
            | 12088181168217 => 128030130176
            | _ => 0
          else
            match m with
            | 12313751250339 => 1724636885537
            | 12453403726071 => 1863195857493
            | 13170704854923 => 3765592064
            | 13570623531927 => 3363683945589
            | 14253228541629 => 150623682560
            | 14583134980953 => 154447953920
            | 17451948419829 => 154447953920
            | 18583323288453 => 195810787328
            | _ => 0
        else
          if m < 28608875416737 then
            match m with
            | 18862318240227 => 5392424960
            | 18886355139267 => 3461526671809
            | 20717628231069 => 183342448640
            | 23906046581109 => 252604252160
            | 24428248212753 => 215696998400
            | 26257460998923 => 2490541801961
            | 27603842114079 => 4371550505373
            | _ => 0
          else
            match m with
            | 28608875416737 => 252604252160
            | 29575258911891 => 5172883456
            | 31739009055831 => 3734272738869
            | 32484300772077 => 1201998090415
            | 35393342632263 => 315545890816
            | 38302384492449 => 1131255151907
            | 40417369300539 => 7054667776
            | 40874842996911 => 3768156002029
            | _ => 0
  else
    if m < 334615945870899 then
      if m < 146045808389943 then
        if m < 73210886814681 then
          if m < 52983197196237 then
            match m with
            | 43374337112799 => 2372940429149
            | 44392848248133 => 12471730362535
            | 46472054322771 => 8104824832
            | 48368327195727 => 430334734336
            | 49938551933193 => 1823490047915
            | 51043076059437 => 14909846017007
            | 52343806143321 => 12440258397883
            | _ => 0
          else
            match m with
            | 52983197196237 => 558181744640
            | 55614097796103 => 494394314752
            | 59848684023051 => 10423668736
            | 60185119532769 => 329008502627
            | 61574719373937 => 9866948049843
            | 65735439828597 => 6531141586327
            | 68245721933697 => 19786030893443
            | 71622195634143 => 635843792896
            | _ => 0
        else
          if m < 97021056850641 then
            match m with
            | 73210886814681 => 21463851089211
            | 74914993264419 => 13033885696
            | 77508951439689 => 19736897936107
            | 78469206479433 => 22389691760619
            | 82283681126493 => 3041777963999
            | 84147637724073 => 19340523966923
            | 89652368988567 => 795067027456
            | _ => 0
          else
            match m with
            | 97021056850641 => 16810429119123
            | 100682606266011 => 17495535616
            | 101055974661873 => 26373307184691
            | 110585813439717 => 21854564694727
            | 120489020613423 => 1067227672576
            | 126495808298937 => 9003010859931
            | 130392227787129 => 18183644494427
            | 134042043316797 => 1432565775680
            | _ => 0
      else
        if m < 257995149107157 then
          if m < 221938465163877 then
            match m with
            | 146045808389943 => 42134287520
            | 158049573463089 => 1685371500800
            | 160410969870921 => 1432565775680
            | 173595433147983 => 52076705507341
            | 189141292832877 => 1685371500800
            | 202063378731291 => 716282887840
            | 206064633755673 => 2190982951040
            | _ => 0
          else
            match m with
            | 221938465163877 => 24353618186560
            | 226070908877583 => 800551462880
            | 226333286256231 => 17577611337733
            | 234891105903531 => 67247484928
            | 241813551596463 => 716282887840
            | 246601938756789 => 2190982951040
            | 248307391718001 => 27218749737920
            | 254079694048257 => 2696594401280
            | _ => 0
        else
          if m < 281099192310783 then
            match m with
            | 257995149107157 => 2286414487552
            | 261688638029049 => 28651315513600
            | 263760149752407 => 62693340322869
            | 266870591257347 => 56619472379649
            | 270543874558419 => 800551462880
            | 274085969170167 => 969088612960
            | 279071139364479 => 66595269031037
            | _ => 0
          else
            match m with
            | 281099192310783 => 2488156942336
            | 287380461670533 => 2568282129920
            | 292780357398837 => 32022058515200
            | 304062584680701 => 2696594401280
            | 304203235514409 => 2689899397120
            | 311000773588659 => 56941449730417
            | 321000759486099 => 91710681088
            | 325327848030801 => 10413661007360
            | _ => 0
    else
      if m < 489223493417043 then
        if m < 405391703248917 then
          if m < 374314127813703 then
            match m with
            | 334615945870899 => 3543425167360
            | 341188983759393 => 37246710167680
            | 343914322982769 => 3668101598720
            | 352574604681453 => 3118163156992
            | 357327308492847 => 300236917039823
            | 367528989727053 => 99561608181391
            | 369087968629611 => 105362722816
            | _ => 0
          else
            match m with
            | 374314127813703 => 40828124606880
            | 377741961308943 => 74215905738701
            | 377754849347337 => 1788706816
            | 381726288760509 => 41628676069760
            | 384148449876807 => 3393295200256
            | 389326768954893 => 10413661007360
            | 397608583955121 => 43660796208640
            | 400442033583207 => 3543425167360
            | _ => 0
        else
          if m < 444591062305929 then
            match m with
            | 405391703248917 => 3582332575744
            | 405482021261163 => 3877633488841
            | 411583641826203 => 1946533888
            | 415722295072161 => 3668427243520
            | 421326229416939 => 376167960638659
            | 433355077439361 => 126690307035523
            | 441695437868223 => 3898420744192
            | _ => 0
          else
            match m with
            | 444591062305929 => 14201928066560
            | 445397237961291 => 2674301384233
            | 445412434305069 => 2104360960
            | 452067278727141 => 4037111283712
            | 457284120433371 => 4832447426560
            | 475327151621091 => 135507693568
            | 477999172487529 => 4214508912640
            | 488321330729463 => 195828250179527
            | _ => 0
      else
        if m < 626120237238111 then
          if m < 561473836653807 then
            match m with
            | 489223493417043 => 4364444631040
            | 502262886377637 => 133296005823879
            | 511192597550481 => 16316025489920
            | 523196362623627 => 16758093174784
            | 532051599152997 => 14201928066560
            | 538133599122273 => 94251089920
            | 538657584444441 => 73415657669243
            | _ => 0
          else
            match m with
            | 561473836653807 => 502669371836943
            | 569431911823929 => 62357727178240
            | 570049768231713 => 492885093376
            | 575781867576531 => 536410944039771
            | 586324667700387 => 2772090880
            | 607222718135649 => 6454310919680
            | 611755075757133 => 16316025489920
            | 616903173839799 => 19715403735040
            | _ => 0
        else
          if m < 737379051261237 then
            match m with
            | 626120237238111 => 16758093174784
            | 643995946490589 => 5749316485120
            | 658335524253561 => 20984148124160
            | 662036314860459 => 446967727367939
            | 666949542870303 => 170872670577821
            | 677582174545353 => 614946225407097
            | 726676367604957 => 6454310919680
            | _ => 0
          else
            match m with
            | 737379051261237 => 209411475334999
            | 738261175250907 => 19715403735040
            | 786403192339611 => 90341635878073
            | 803412996150303 => 7120735098880
            | 909500317447491 => 9626736111616
            | 977070043723851 => 10348013418496
            | 1205140712114493 => 24001845273151
            | 1462669921354257 => 256060260352
            | _ => 0

private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

private def ruled (x y : ℕ) : Prop :=
  3 ∣ x ∨ 31 ∣ x ∨ ∀ p ∈ Ico 81 200, p ∣ x → ¬ p^2 ∣ x ∧ ¬ p+1 ∣ y

private instance (x y : ℕ) : Decidable (ruled x y) := by unfold ruled; infer_instance

private def exceptional (m g : ℕ) : Prop :=
  (m = 4207252203 ∧ g = 8255569920) ∨
    (m = 5485404771 ∧ g = 10732240896) ∨
    (m = 6467865327 ∧ g = 12626165760)

private instance (m g : ℕ) : Decidable (exceptional m g) := by unfold exceptional; infer_instance

private def impossible (d e a b c h u t s r : ℕ) : Prop :=
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  (blocks m g (mult m) 2 ∧ blocks m g (mult m) 6) ∨
    (exceptional m g ∧ 79 ≤ r)

private instance (d e a b c h u t s r : ℕ) : Decidable (impossible d e a b c h u t s r) := by
  unfold impossible; dsimp only; infer_instance

private def sweep (get : ℕ → View) (proj : View → ℕ) (ok : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | fuel+1 =>
    let y := get lo
    !(y.live && decide (y.u ≤ 31 ∧ y.t ≤ 37)) || (ok (proj y) && sweep get proj ok (proj y+1) fuel)

private def check (d e a b c h i j l : ℕ) : Bool :=
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 13
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 7
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  sweep (fun z => f z 0 0 0) View.u level₁ 0 2

private def feasible (d e : ℕ) : Prop :=
  coef d e % 7 ≠ 0 ∧ coef d e % 11 ≠ 0 ∧ coef d e % 9 ≠ 0

private instance (d e : ℕ) : Decidable (feasible d e) := by unfold feasible; infer_instance

private def tails (d e : ℕ) : Prop :=
  ∀ a ∈ range 5, ∀ b ∈ range (5-a), ∀ c ∈ range (5-a-b), ∀ h ∈ range (5-a-b-c),
  ∀ i ∈ range (5-a-b-c-h), ∀ j ∈ range (5-a-b-c-h-i), ∀ l ∈ range (5-a-b-c-h-i-j),
    7^d*11^e*31^(a+b+c+h+i+j+l) ≤ 1089420 → check d e a b c h i j l = true

private instance (d e : ℕ) : Decidable (tails d e) := by unfold tails; infer_instance

set_option maxRecDepth 4096 in
private theorem certificate : ∀ d ∈ range 1, ∀ e ∈ range 7,
    7^d*11^e ≤ 1089420 → feasible d e → tails d e := by decide +kernel

private theorem seek_le {k a p x : ℕ} (low : x ≤ p) (ok : accept k a p = true) (fuel : ℕ) :
    seek k a x fuel ≤ p := by
  induction fuel generalizing x with
  | zero => exact low
  | succ fuel ih =>
    rw [seek]
    split
    · exact low
    · have : x ≠ p := by rintro rfl; contradiction
      exact ih (by omega)

private theorem floor_le {k a p x : ℕ} (low : x ≤ p) (ok : accept k a p = true) :
    floorAt k a x ≤ p := by
  unfold floorAt; exact seek_le low ok _

private theorem ratio {x y : ℕ} (le : x ≤ y) (a : ℕ) :
    geom y a * x^a ≤ y^a * geom x a := by
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    rw [geom, geom, add_mul, mul_add]
    apply Nat.add_le_add_right
    rw [pow_succ,pow_succ, ← mul_assoc,mul_right_comm (y^a)]
    exact Nat.mul_le_mul ih le

private theorem pos_floor {k a p : ℕ} (p0 : 0 < p) : 0 < floorAt k a p := by
  unfold floorAt
  suffices ∀ f x, 0 < x → 0 < seek k a x f from this 40 p p0
  intro f
  induction f with
  | zero => exact fun _ h => h
  | succ f ih =>
    intro x hx
    rw [seek]; split
    · exact hx
    · exact ih _ (by omega)

private def eligible (d e a b c h i j l u t s r : ℕ) : Prop :=
  ∀ z₁ z₂ z₃ z₄ : ℕ, z₁ ≤ u → z₂ ≤ t → z₃ ≤ s → z₄ ≤ r →
    let x := scan d e a b c h i j l z₁ z₂ z₃ z₄
    x.live = true ∧ x.u ≤ u ∧ x.t ≤ t ∧ x.s ≤ s ∧ x.r ≤ r

private theorem compare_scan {d e a b c h i j l u t s r p q w : ℕ} {u₁ t₁ s₁ r₁ p₁ q₁ w₁ : ℕ}
    (hu : u₁ ≤ u) (ht : t₁ ≤ t) (hs : s₁ ≤ s) (hr : r₁ ≤ r) (hp : p₁ ≤ p) (hq : q₁ ≤ q) (hw : w₁ ≤ w)
    (u₀ : 0 < u₁) (t₀ : 0 < t₁) (s₀ : 0 < s₁) (r₀ : 0 < r₁) (p₀ : 0 < p₁) (q₀ : 0 < q₁) (w₀ : 0 < w₁)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1) < 10^21 ∧ 2*(core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1)) < coef d e*geom u₁ (a+1)*geom t₁ (b+1)*geom s₁ (c+1)*geom r₁ (h+1)*geom p₁ (i+1)*geom q₁ (j+1)*geom w₁ (l+1) := by
  have p0 : 0 < core d e := by unfold core; positivity
  have less : core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1) ≤ core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (core d e)) (Nat.pow_le_pow_left hu (a+1))) (Nat.pow_le_pow_left ht (b+1))) (Nat.pow_le_pow_left hs (c+1))) (Nat.pow_le_pow_left hr (h+1))) (Nat.pow_le_pow_left hp (i+1))) (Nat.pow_le_pow_left hq (j+1))) (Nat.pow_le_pow_left hw (l+1)))
  refine ⟨less.trans_lt small, ?_⟩
  have start : coef d e * core d e ≤ core d e * coef d e := le_of_eq (mul_comm ..)
  have y1 := mul_bound start (ratio hu (a+1))
  have y2 := mul_bound y1 (ratio ht (b+1))
  have y3 := mul_bound y2 (ratio hs (c+1))
  have y4 := mul_bound y3 (ratio hr (h+1))
  have y5 := mul_bound y4 (ratio hp (i+1))
  have y6 := mul_bound y5 (ratio hq (j+1))
  have y7 := mul_bound y6 (ratio hw (l+1))
  have final := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ab (by positivity)) y7
  rw [mul_assoc 2,mul_left_comm 2] at final
  exact Nat.lt_of_mul_lt_mul_left final

set_option maxHeartbeats 900000 in
private theorem valid_scan_with (F : ℕ → ℕ → ℕ → ℕ)
    (loF : ∀ {k a p x}, x ≤ p → accept k a p = true → F k a x ≤ p)
    (posF : ∀ {k a p}, 0 < p → 0 < F k a p)
    {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (tl : 37 ≤ t) (ts : 61 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (fu : accept (coef d e) a u = true) (ft : accept (coef d e) b t = true)
    (fs : accept (coef d e) c s = true) (fr : accept (coef d e) h r = true)
    (fp : accept (coef d e) i p = true) (fq : accept (coef d e) j q = true)
    (fw : accept (coef d e) l w = true)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    ∀ z₁ z₂ z₃ z₄ : ℕ, z₁ ≤ u → z₂ ≤ t → z₃ ≤ s → z₄ ≤ r →
    let x := scanWith F d e a b c h i j l z₁ z₂ z₃ z₄
    x.live = true ∧ x.u ≤ u ∧ x.t ≤ t ∧ x.s ≤ s ∧ x.r ≤ r := by
  intro z₁ z₂ z₃ z₄ zu zt zs zr
  let k := coef d e
  let u₁ := F k a (max 31 z₁)
  have hu : u₁ ≤ u := loF (k:=k) (a:=a) (x:=(max 31 z₁)) (max_le ul zu) fu
  have u₀ : 0 < u₁ := posF (k:=k) (a:=a) (p:=(max 31 z₁)) (lt_of_lt_of_le (by decide : 0 < 31) (le_max_left _ _))
  let t₁ := F k b (max 37 z₂)
  have ht : t₁ ≤ t := loF (k:=k) (a:=b) (x:=(max 37 z₂)) (max_le tl zt) ft
  have t₀ : 0 < t₁ := posF (k:=k) (a:=b) (p:=(max 37 z₂)) (lt_of_lt_of_le (by decide : 0 < 37) (le_max_left _ _))
  let s₁ := F k c (max 61 z₃)
  have hs : s₁ ≤ s := loF (k:=k) (a:=c) (x:=(max 61 z₃)) (max_le ts zs) fs
  have s₀ : 0 < s₁ := posF (k:=k) (a:=c) (p:=(max 61 z₃)) (lt_of_lt_of_le (by decide : 0 < 61) (le_max_left _ _))
  let r₁ := F k h (max (s₁+1) z₄)
  have hr : r₁ ≤ r := loF (k:=k) (a:=h) (x:=(max (s₁+1) z₄)) (max_le (Nat.le_trans (Nat.succ_le_succ hs) ((Nat.le_succ _).trans sr)) zr) fr
  have r₀ : 0 < r₁ := posF (k:=k) (a:=h) (p:=(max (s₁+1) z₄)) (lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _))
  let p₁ := F k i (r₁+1)
  have hp : p₁ ≤ p := loF (k:=k) (a:=i) (x:=(r₁+1)) (Nat.le_trans (Nat.succ_le_succ hr) ((Nat.le_succ _).trans rp)) fp
  have p₀ : 0 < p₁ := posF (k:=k) (a:=i) (p:=(r₁+1)) (Nat.succ_pos _)
  let q₁ := F k j (p₁+1)
  have hq : q₁ ≤ q := loF (k:=k) (a:=j) (x:=(p₁+1)) (Nat.le_trans (Nat.succ_le_succ hp) ((Nat.le_succ _).trans pq)) fq
  have q₀ : 0 < q₁ := posF (k:=k) (a:=j) (p:=(p₁+1)) (Nat.succ_pos _)
  let w₁ := F k l (q₁+1)
  have hw : w₁ ≤ w := loF (k:=k) (a:=l) (x:=(q₁+1)) (Nat.le_trans (Nat.succ_le_succ hq) ((Nat.le_succ _).trans qw)) fw
  have w₀ : 0 < w₁ := posF (k:=k) (a:=l) (p:=(q₁+1)) (Nat.succ_pos _)
  refine ⟨?_,hu,ht,hs,hr⟩
  exact decide_eq_true (compare_scan hu ht hs hr hp hq hw u₀ t₀ s₀ r₀ p₀ q₀ w₀ small ab)

set_option maxHeartbeats 900000 in
private theorem valid_scan {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (tl : 37 ≤ t) (ts : 61 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (fu : accept (coef d e) a u = true) (ft : accept (coef d e) b t = true)
    (fs : accept (coef d e) c s = true) (fr : accept (coef d e) h r = true)
    (fp : accept (coef d e) i p = true) (fq : accept (coef d e) j q = true)
    (fw : accept (coef d e) l w = true)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) : eligible d e a b c h i j l u t s r := by
  exact valid_scan_with floorAt floor_le pos_floor ul tl ts sr rp pq qw
    fu ft fs fr fp fq fw small ab

private theorem hit {get : ℕ → View} {proj : View → ℕ} {ok : ℕ → Bool} {x lo fuel : ℕ}
    (h : ∀ z ≤ x, (get z).live = true ∧ ((get z).u ≤ 31 ∧ (get z).t ≤ 37) ∧ proj (get z) ≤ x)
    (low : lo ≤ x) (certificate₁ : sweep get proj ok lo fuel = true) : ok x = true := by
  induction fuel generalizing lo with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨live,up,le⟩ := h lo low
    simp only [sweep,live,decide_eq_true up,Bool.and_self,Bool.not_true,Bool.false_or,
      Bool.and_eq_true] at certificate₁
    rcases le.eq_or_lt with e|lt
    · exact e ▸ certificate₁.1
    · exact ih lt certificate₁.2

private theorem narrow {d e a b c h i j l u t s r : ℕ}
    (ok : eligible d e a b c h i j l u t s r) (uu : u ≤ 31) (tu : t ≤ 37)
    (hc : check d e a b c h i j l = true) : impossible d e a b c h u t s r := by
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 13
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 7
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  change sweep (fun z => f z 0 0 0) View.u level₁ 0 2 = true at hc
  have cu := hit (x:=u) (fun z hz => by
    have hy := ok z 0 0 0 hz (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.1⟩) (Nat.zero_le _) hc
  change sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2 = true at cu
  have ct := hit (x:=t) (fun z hz => by
    have hy := ok u z 0 0 (le_refl _) hz (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.1⟩) (Nat.zero_le _) cu
  change sweep (fun z => f u t z 0) View.s (level₃ u t) 0 7 = true at ct
  have cs := hit (x:=s) (fun z hz => by
    have hy := ok u t z 0 (le_refl _) (le_refl _) hz (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.2.1⟩) (Nat.zero_le _) ct
  change sweep (f u t s) View.r (last u t s) 0 13 = true at cs
  have cr := hit (x:=r) (fun z hz => by
    have hy := ok u t s z (le_refl _) (le_refl _) (le_refl _) hz
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.2.2⟩) (Nat.zero_le _) cs
  exact of_decide_eq_true cr

private theorem reject {m s c z x : ℕ} (block : blocks m s c z)
    (pos : 0 < m) (lt : m*x < 10^21) (dv : s ∣ 2*(m*x)+z) : False := by
  have xu : x ≤ 10^21/m := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact lt.le)
  have hi := (Nat.add_le_add_right (Nat.mul_le_mul_left ((c*(2*m))%s) xu) ((c*z)%s)).trans_lt block.2
  have hm : s ∣ c*(2*(m*x)+z) := dvd_mul_of_dvd_right dv c
  rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
    Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mod_eq_of_lt hi] at hm
  have := block.1
  omega

private def safe (y : ℕ) : Prop := y%7 ≠ 0 ∧ y%11 ≠ 0 ∧ y%9 ≠ 0

private theorem safe_of_dvd {x y : ℕ} (h : safe y) (d : x ∣ y) : safe x := by
  unfold safe at *
  simp only [ne_eq,← Nat.dvd_iff_mod_eq_zero] at *
  exact ⟨fun a => h.1 (a.trans d),fun a => h.2.1 (a.trans d),fun a => h.2.2 (a.trans d)⟩

private theorem accept_of {k a x : ℕ} (hp : x.Prime) (lo : 31 ≤ x)
    (h : safe (k*geom x (a+1))) : accept k a x = true := by
  have nd : ∀ p : ℕ, p.Prime → p < 31 → x%p ≠ 0 := by
    intro p hpl pl
    exact fun e => (pl.trans_le lo).ne ((Nat.prime_dvd_prime_iff_eq hpl hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e))
  unfold accept
  simp only [Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨nd 2 (by decide) (by decide),nd 3 (by decide) (by decide)⟩,
    nd 5 (by decide) (by decide)⟩,nd 7 (by decide) (by decide)⟩,nd 11 (by decide) (by decide)⟩,
    nd 13 (by decide) (by decide)⟩,h.1⟩,h.2.1⟩,h.2.2⟩

private theorem checked {d e a b c h i j l : ℕ}
    (d7 : d < 1) (ht : 7^d*11^e*31^(a+b+c+h+i+j+l) ≤ 1089420) (ok : safe (coef d e)) :
    check d e a b c h i j l = true := by
  have hp : 0 < 7^d*11^e := by positivity
  have bk := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
  have e6 : e < 7 := by
    by_contra! he
    exact (by decide : ¬11^7 ≤ 1089420) ((Nat.pow_le_pow_right (by decide : 0 < 11) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans bk))
  have al : a+b+c+h+i+j+l < 5 := by
    by_contra! ha
    exact (by decide : ¬31^5 ≤ 1089420) ((Nat.pow_le_pow_right (by decide : 0 < 31) ha).trans
      ((Nat.le_mul_of_pos_left _ hp).trans ht))
  exact certificate d (mem_range.mpr d7) e (mem_range.mpr e6) bk ok
    a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) c (mem_range.mpr (by omega))
    h (mem_range.mpr (by omega)) i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) l (mem_range.mpr (by omega)) ht

private theorem factor_size {d e a b c h i j l u t s r p q w : ℕ} :
    core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 693*u*t*s*r*p*q*w*(7^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l)) := by
  unfold core; ring

private theorem bound_extra {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (ut : u+6 ≤ t) (ts : t+24 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 7^d*11^e*31^(a+b+c+h+i+j+l) ≤ 1089420 := by
  have lo : 693*31*37*61*63*65*67*69 ≤ 693*u*t*s*r*p*q*w :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 61 ≤ s)) (by omega : 63 ≤ r)) (by omega : 65 ≤ p)) (by omega : 67 ≤ q)) (by omega : 69 ≤ w))
  have he : 31^(a+b+c+h+i+j+l) ≤ u^a*t^b*s^c*r^h*p^i*q^j*w^l := by
    simp only [pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ul a) (Nat.pow_le_pow_left (by omega : 31 ≤ t) b)) (Nat.pow_le_pow_left (by omega : 31 ≤ s) c)) (Nat.pow_le_pow_left (by omega : 31 ≤ r) h)) (Nat.pow_le_pow_left (by omega : 31 ≤ p) i)) (Nat.pow_le_pow_left (by omega : 31 ≤ q) j)) (Nat.pow_le_pow_left (by omega : 31 ≤ w) l))
  rw [factor_size] at small
  have := (Nat.mul_le_mul lo (Nat.mul_le_mul_left (7^d*11^e) he)).trans_lt small
  omega

set_option maxHeartbeats 900000 in
private theorem leftover {m g x y z : ℕ} (he : exceptional m g)
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (tiny : z = 2 ∨ z = 6) : ruled x y := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have dz : 6 ∣ z := by
      have dl : 6 ∣ 2*(4207252203*x) := ⟨1402417401*x,by ring⟩
      exact (Nat.dvd_add_right dl).mp (eq ▸ (dvd_mul_of_dvd_left (by decide : 6 ∣ 8255569920) y))
    have ez : z = 6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ dz))
    have eb : x + 1294569801 + 1375928320*(1319492585*x) = 1375928320*(1294569801*y) := by
      linarith only [eq,ez]
    have dv : 1375928320 ∣ x + 1294569801 := by
      refine ⟨1294569801*y - 1319492585*x, ?_⟩
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
    obtain ⟨j,hj⟩ := dv
    clear eb
    have hx : x = 81358519+1375928320*(j-1) := by clear eq; omega
    have bound : j-1 < 173 := by clear eq; omega
    have hy : y = 82924816+1402417401*(j-1) := by linarith only [eq,ez,hx]
    have cert : ∀ i ∈ range 173, ruled (81358519+1375928320*i) (82924816+1402417401*i) := by decide +kernel
    rw [hx,hy]; exact cert _ (mem_range.mpr bound)
  · have dz : 6 ∣ z := by
      have dl : 6 ∣ 2*(5485404771*x) := ⟨1828468257*x,by ring⟩
      exact (Nat.dvd_add_right dl).mp (eq ▸ (dvd_mul_of_dvd_left (by decide : 6 ∣ 10732240896) y))
    have ez : z = 6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ dz))
    have eb : x + 1761037793 + 1788706816*(1800184175*x) = 1788706816*(1761037793*y) := by
      linarith only [eq,ez]
    have dv : 1788706816 ∣ x + 1761037793 := by
      refine ⟨1761037793*y - 1800184175*x, ?_⟩
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
    obtain ⟨j,hj⟩ := dv
    clear eb
    have hx : x = 27669023+1788706816*(j-1) := by clear eq; omega
    have bound : j-1 < 102 := by clear eq; omega
    have hy : y = 28284082+1828468257*(j-1) := by linarith only [eq,ez,hx]
    have cert : ∀ i ∈ range 102, ruled (27669023+1788706816*i) (28284082+1828468257*i) := by decide +kernel
    rw [hx,hy]; exact cert _ (mem_range.mpr bound)
  · have dz : 6 ∣ z := by
      have dl : 6 ∣ 2*(6467865327*x) := ⟨2155955109*x,by ring⟩
      exact (Nat.dvd_add_right dl).mp (eq ▸ (dvd_mul_of_dvd_left (by decide : 6 ∣ 12626165760) y))
    have ez : z = 6 := tiny.resolve_left (fun h => (by decide : ¬6 ∣ 2) (h ▸ dz))
    have eb : x + 314829869 + 2104360960*(322548782*x) = 2104360960*(314829869*y) := by
      linarith only [eq,ez]
    have dv : 2104360960 ∣ x + 314829869 := by
      refine ⟨314829869*y - 322548782*x, ?_⟩
      rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
    obtain ⟨j,hj⟩ := dv
    clear eb
    have hx : x = 1789531091+2104360960*(j-1) := by clear eq; omega
    have bound : j-1 < 73 := by clear eq; omega
    have hy : y = 1833406327+2155955109*(j-1) := by linarith only [eq,ez,hx]
    have cert : ∀ i ∈ range 73, ruled (1789531091+2104360960*i) (1833406327+2155955109*i) := by decide +kernel
    rw [hx,hy]; exact cert _ (mem_range.mpr bound)

private theorem residual {m g p q w i j l z : ℕ} (he : exceptional m g)
    (rp : 81 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hp : p.Prime) (hq : q.Prime) (hw : w.Prime) (tiny : z = 2 ∨ z = 6)
    (lt : m*(p^(i+1)*q^(j+1)*w^(l+1)) < 10^21)
    (eq : g*(geom p (i+1)*geom q (j+1)*geom w (l+1)) = 2*(m*(p^(i+1)*q^(j+1)*w^(l+1)))+z) : False := by
  let x := p^(i+1)*q^(j+1)*w^(l+1)
  let y := geom p (i+1)*geom q (j+1)*geom w (l+1)
  change g*y = 2*(m*x)+z at eq
  have up : p < 200 := by
    by_contra! h
    have hg : g*(200*200*200) ≤ (2*m)*(199*199*199) := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have hg' := Nat.mul_le_mul_right x hg
    have h₁ : y*(199*199*199) ≤ x*(200*200*200) := mul_bound
      (mul_bound (geom_le h (by decide) (i+1)) (geom_le (by omega : 200 ≤ q) (by decide) (j+1)))
      (geom_le (by omega : 200 ≤ w) (by decide) (l+1))
    have ht : g*y ≤ 2*(m*x) := by
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 199*199*199)
      linarith only [Nat.mul_le_mul_left g h₁,hg']
    omega
  have hdiv : p ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero i)) _) _
  have forbid (f : ℕ) (hf : f.Prime) (fs : f < 81) (h : f ∣ x) : False := by
    rcases hf.dvd_mul.mp h with h|h
    · rcases hf.dvd_mul.mp h with h|h
      · exact (ne_of_lt (by omega : f < p)) ((Nat.prime_dvd_prime_iff_eq hf hp).mp (hf.dvd_of_dvd_pow h))
      · exact (ne_of_lt (by omega : f < q)) ((Nat.prime_dvd_prime_iff_eq hf hq).mp (hf.dvd_of_dvd_pow h))
    · exact (ne_of_lt (by omega : f < w)) ((Nat.prime_dvd_prime_iff_eq hf hw).mp (hf.dvd_of_dvd_pow h))
  rcases leftover he lt eq tiny with hd | hd | no
  · exact forbid 3 (by decide) (by decide) hd
  · exact forbid 31 (by decide) (by decide) hd
  obtain ⟨sq,succ⟩ := no p (mem_Ico.mpr ⟨rp,up⟩) hdiv
  by_cases hi : i = 0
  · apply succ
    unfold y
    rw [hi, show geom p (0+1) = p+1 by simp [geom,add_comm]]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact sq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2 ≤ i+1)) _) _)


private theorem no_small {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (d7 : d < 1) (uu : u ≤ 31) (tu : t ≤ 37) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+6 ≤ t)
    (hs₀ : s.Prime) (ts : t+24 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (eq : coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) = 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) + z) (tiny : z=2 ∨ z=6) : False := by
  have ds : safe (coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) := by
    have mul : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 693*(u*t*s*r*p*q*w*(7^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l))) := by
      rw [factor_size]; ring
    rw [eq,mul]
    unfold safe
    omega
  have fu := accept_of hu (by omega) (k:=coef d e) (a:=a)
    (safe_of_dvd ds ⟨geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have ft := accept_of ht (by omega) (k:=coef d e) (a:=b)
    (safe_of_dvd ds ⟨geom u (a+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fs := accept_of hs₀ (by omega) (k:=coef d e) (a:=c)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fr := accept_of hr (by omega) (k:=coef d e) (a:=h)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fp := accept_of hp (by omega) (k:=coef d e) (a:=i)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fq := accept_of hq (by omega) (k:=coef d e) (a:=j)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom w (l+1),by ring⟩)
  have fw := accept_of hw₀ (by omega) (k:=coef d e) (a:=l)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1),by ring⟩)
  have ck := checked d7 (bound_extra ul ut ts sr rp pq qw small) (safe_of_dvd ds
    ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1), by ring⟩)
  have narrowest := narrow (valid_scan ul (by omega) (by omega) sr rp pq qw
    fu ft fs fr fp fq fw small (by omega)) uu tu ck
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let y := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  let x := p^(i+1)*q^(j+1)*w^(l+1)
  have pos : 0 < m := by
    have := hu.pos; have := ht.pos; have := hs₀.pos; have := hr.pos
    unfold m core; positivity
  have lt : m*x < 10^21 := by
    unfold m x; simpa only [mul_assoc] using small
  have dv : y ∣ 2*(m*x)+z := by
    have ort : m*x = core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by unfold m x; ring
    rw [ort, ← eq]
    exact ⟨geom p (i+1)*geom q (j+1)*geom w (l+1),by unfold y; ring⟩
  rcases narrowest with hn | ⟨he,hr₁⟩
  · rcases tiny with rfl|rfl
    · exact reject hn.1 pos lt dv
    · exact reject hn.2 pos lt dv
  · have e : y*(geom p (i+1)*geom q (j+1)*geom w (l+1)) = 2*(m*x)+z := by
      unfold m x y; simpa only [mul_assoc] using eq
    exact residual he (by omega : 81 ≤ p) pq qw hp hq hw₀ tiny lt e

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 5 ∧ z ≠ 6 ∧ z ≠ 26 ∧ z ≠ 59

private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 59 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 4*p+59 ≤ n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro z hi hall
    have sub : A.properDivisors ⊆ (A*p^i*p).properDivisors := by
      intro d hd
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨(a.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        b.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)).trans (Nat.le_mul_of_pos_right _ hp.pos))⟩
    by_cases hz : z ≤ n
    · obtain ⟨T,hT,eT⟩ := ha z hz hall
      exact ⟨T,hT.trans sub,eT⟩
    let b := (z-60)/p
    let y := 4*(b/4)
    have yt : y ≤ b ∧ b ≤ y+3 ∧ allowed y := by
      have br : b%4 + y = b := Nat.mod_add_div b 4
      have by4 : y%4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)
      unfold allowed; omega
    have bh : b*p ≤ z-60 := Nat.div_mul_le_self _ _
    have bl : z-60 < b*p+p := Nat.lt_div_mul_add (a := z-60) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, show 3*p = p+p+p by ring] at yl
    obtain ⟨T,hT,eT⟩ := ha (z-y*p) (by omega) (large (by omega))
    obtain ⟨U,hU,eU⟩ := ih y (Nat.le_of_mul_le_mul_right (by omega) hp.pos) yt.2.2
    have dis : Disjoint T (U.image (· * p)) := by
      refine disjoint_left.mpr ?_
      intro d hd h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hp.coprime_iff_not_dvd.mp hc.symm
        ((dvd_mul_left ..).trans (Nat.mem_properDivisors.mp (hT hd)).1)
    refine ⟨T ∪ U.image (· * p),union_subset (hT.trans sub) ?_,?_⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
    · rw [sum_union dis, sum_image, eT]
      · rw [← sum_mul, eU]; omega
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def seed : List ℕ := [1,3,7,9,11,21,33,63,77,99,231]

private theorem first : Covers (693:ℕ).properDivisors 480 := by
  have cert : ∀ z ∈ range 481, allowed z → possible seed z = true := by decide +kernel
  intro z hz ok
  obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) (cert z (mem_range.mpr (by omega)) ok)
  exact ⟨T,hT.trans (by decide +kernel),eT⟩

private def reserve (p : ℕ) : List ℕ :=
  if p = 7 then [1,3,9,11,33,99] else [1,3,7,9,21,63]

private theorem shift {p : ℕ} (hp : p=7 ∨ p=11) :
    (reserve p).Nodup ∧ (∀ d ∈ reserve p, d ∣ 693 ∧ d < 693 ∧ ¬ p ∣ d) ∧
    (∀ r ∈ range p, ∃ j ∈ range 8, ∃ k ∈ range 8,
       j ≠ k ∧ possible (reserve p) (r+j*p) = true ∧ possible (reserve p) (r+k*p) = true) := by
  rcases hp with rfl|rfl <;> decide +kernel

private theorem repeat_base {A n p : ℕ} (hp : p=7 ∨ p=11)
    (dv : 693 ∣ A) (np : 0 < A) (nl : 480 ≤ n) (hc : Covers A.properDivisors n) :
    Covers (A*p).properDivisors (n*p) := by
  intro z hi ok
  have pp : 0 < p := by omega
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  obtain ⟨nd,rsv,sh⟩ := shift hp
  let r := z%p
  obtain ⟨j,hj,k,hk,jk,cj,ck⟩ := sh r (mem_range.mpr (Nat.mod_lt z pp))
  have yl : 43 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  have jb := mem_range.mp hj
  have kb := mem_range.mp hk
  obtain ⟨v,vb,c,neq⟩ : ∃ v < 8, possible (reserve p) (r+v*p) = true ∧ z/p-v ≠ 59 := by
    by_cases h : z/p-j = 59
    · exact ⟨k,kb,ck,by omega⟩
    · exact ⟨j,jb,cj,h⟩
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) (by unfold allowed y; omega)
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact (rsv _ (List.mem_toFinset.mp (hT hd))).2.2 (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl,_⟩ := rsv d (List.mem_toFinset.mp (hT hd))
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem repeat_many {A n p : ℕ} (hp : p=7 ∨ p=11)
    (dv : 693 ∣ A) (np : 0 < A) (nl : 480 ≤ n) (hc : Covers A.properDivisors n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  have pp : 0 < p := by omega
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    exact repeat_base hp (dv.trans (dvd_mul_right ..)) (by positivity)
      (nl.trans (Nat.le_mul_of_pos_right _ (by positivity))) ih

private theorem core_cover (d e : ℕ) : Covers (core d e).properDivisors (480*7^d*11^e) := by
  rw [show core d e = 693*7^d*11^e by unfold core; ring]
  have h := repeat_many (Or.inl rfl) (dvd_refl 693) (by decide) (le_refl 480) first d
  exact repeat_many (Or.inr rfl) (dvd_mul_right ..) (by positivity)
     (Nat.le_mul_of_pos_right _ (by positivity)) h e

private theorem core_coprime (d e : ℕ) {u : ℕ} (hu : u.Prime) (ul : 31 ≤ u) : (core d e).Coprime u := by
  exact coprime_step (by decide : Nat.Prime 11) hu (by omega)
    (coprime_step (by decide : Nat.Prime 7) hu (by omega)
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<u).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hu).mp h)) |>.pow_left 2) (d+1)) (e+1)

private theorem core_sum (d e : ℕ) : (∑ x ∈ (core d e).divisors, x) = coef d e := by
  unfold core coef
  rw [((Nat.Coprime.mul_left (by decide : Nat.Coprime (3^2) 11)
       ((by decide : Nat.Coprime 7 11).pow_left (d+1))).pow_right (e+1)).sum_divisors_mul,
    ((by decide : Nat.Coprime (3^2) 7).pow_right (d+1)).sum_divisors_mul,
    geom_eq (by decide : Nat.Prime 11),geom_eq (by decide : Nat.Prime 7),
    show (∑ x ∈ (3^2:ℕ).divisors, x) = 13 by decide]

private theorem core_bound (d e : ℕ) : coef d e * (9*6*10) ≤ core d e * (13*7*11) := by
  have start : 13*9 ≤ 3^2*13 := by decide
  exact mul_bound (mul_bound start (geom_le (by decide : 7 ≤ 7) (by decide) (d+1)))
    (geom_le (by decide : 11 ≤ 11) (by decide) (e+1))

set_option maxHeartbeats 800000 in
private theorem limits {u t s r p q w : ℕ} (ul : 31 ≤ u)
    (ut : u+6 ≤ t) (ts : t+24 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hs : 693*u*t*s*r*p*q*w < 10^21) :
    t ≤ 610 ∧ s ≤ 1100 ∧ r ≤ 2400 ∧ p ≤ 9000 ∧ q ≤ 120000 ∧ w ≤ 280000000 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*610*610*610*610*610*610)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 610 ≤ t)) (by omega : 610 ≤ s)) (by omega : 610 ≤ r)) (by omega : 610 ≤ p)) (by omega : 610 ≤ q)) (by omega : 610 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*37*1100*1100*1100*1100*1100)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 1100 ≤ s)) (by omega : 1100 ≤ r)) (by omega : 1100 ≤ p)) (by omega : 1100 ≤ q)) (by omega : 1100 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*37*61*2400*2400*2400*2400)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 61 ≤ s)) (by omega : 2400 ≤ r)) (by omega : 2400 ≤ p)) (by omega : 2400 ≤ q)) (by omega : 2400 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*37*61*63*9000*9000*9000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 61 ≤ s)) (by omega : 63 ≤ r)) (by omega : 9000 ≤ p)) (by omega : 9000 ≤ q)) (by omega : 9000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*37*61*63*65*120000*120000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 61 ≤ s)) (by omega : 63 ≤ r)) (by omega : 65 ≤ p)) (by omega : 120000 ≤ q)) (by omega : 120000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 693*31*37*61*63*65*67*280000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 693) (by omega : 31 ≤ u)) (by omega : 37 ≤ t)) (by omega : 61 ≤ s)) (by omega : 63 ≤ r)) (by omega : 65 ≤ p)) (by omega : 67 ≤ q)) (by omega : 280000000 ≤ w)))

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

set_option maxHeartbeats 900000 in
private theorem scale {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+6 ≤ t)
    (hs₀ : s.Prime) (ts : t+24 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : 693*u*t*s*r*p*q*w < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    Covers (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors
      (480*7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) := by
  obtain ⟨tu,su,ru,pu,qu,wu⟩ := limits ul ut ts sr rp pq qw hs
  have low : u ≤ 92 := by
    by_contra! huge
    have a₀ := core_bound d e
    have a1 := mul_bound a₀ (geom_le (by omega : 93 ≤ u) (by decide) (a+1))
    have a2 := mul_bound a1 (geom_le (by omega : 93 ≤ t) (by decide) (b+1))
    have a3 := mul_bound a2 (geom_le (by omega : 93 ≤ s) (by decide) (c+1))
    have a4 := mul_bound a3 (geom_le (by omega : 93 ≤ r) (by decide) (h+1))
    have a5 := mul_bound a4 (geom_le (by omega : 93 ≤ p) (by decide) (i+1))
    have a6 := mul_bound a5 (geom_le (by omega : 93 ≤ q) (by decide) (j+1))
    have a7 := mul_bound a6 (geom_le (by omega : 93 ≤ w) (by decide) (l+1))
    omega
  have h₀ := core_cover d e
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have lm₀ : 480 ≤ 480*7^d*11^e := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 7^d)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have h1 := lift h₀ hu cu (by omega) (a+1)
  have lm1 := Nat.mul_le_mul lm₀ ((by omega : 31 ≤ u).trans (first_power (i:=a) hu))
  have h2 := lift h1 ht ct (by omega) (b+1)
  have lm2 := Nat.mul_le_mul lm1 ((by omega : 37 ≤ t).trans (first_power (i:=b) ht))
  have h3 := lift h2 hs₀ cs (by omega) (c+1)
  have lm3 := Nat.mul_le_mul lm2 ((by omega : 61 ≤ s).trans (first_power (i:=c) hs₀))
  have h4 := lift h3 hr cr (by omega) (h+1)
  have lm4 := Nat.mul_le_mul lm3 ((by omega : 63 ≤ r).trans (first_power (i:=h) hr))
  have h5 := lift h4 hp cp (by omega) (i+1)
  have lm5 := Nat.mul_le_mul lm4 ((by omega : 65 ≤ p).trans (first_power (i:=i) hp))
  have h6 := lift h5 hq cq (by omega) (j+1)
  have lm6 := Nat.mul_le_mul lm5 ((by omega : 67 ≤ q).trans (first_power (i:=j) hq))
  have h7 := lift h6 hw₀ cw (by omega) (l+1)
  exact h7

private theorem allow_of {n y z : ℕ} (eq : y = 2*n+z) (ev : 2 ∣ y) (n13 : ¬ 13 ∣ n)
    (ds : 13 ∣ y) (denied : z=2 ∨ z=6 → False) : allowed z := by
  refine ⟨fun h => denied (Or.inl h),by omega,fun h => denied (Or.inr h),?_,by omega⟩
  intro h
  rw [eq,h] at ds
  exact n13 ((by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left (by decide : 13 ∣ 26)).mpr ds))

private theorem geom_single (u : ℕ) : geom u (0+1) = u+1 := by simp [geom,add_comm]

private theorem prev_odd {p y a : ℕ} (hp : p.Prime) (pl : 31 ≤ p)
    (h : ¬ 2 ∣ y*geom p (a+1)) : ¬2 ∣ y ∧ 31^2 ≤ p^(a+1) := by
  refine ⟨fun dv => h (dvd_mul_of_dvd_left dv _), ?_⟩
  have hn : a ≠ 0 := by
    rintro rfl
    apply h
    apply dvd_mul_of_dvd_right
    rw [geom_single]
    obtain ⟨b,rfl⟩ := hp.odd_of_ne_two (by omega)
    omega
  exact (Nat.pow_le_pow_left pl 2).trans (Nat.pow_le_pow_right hp.pos (by omega))

private theorem even_sigma {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+6 ≤ t)
    (hs₀ : s.Prime) (ts : t+24 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 2 ∣ coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
  by_contra h7
  obtain ⟨h6,l6⟩ := prev_odd hw₀ (by omega) h7
  obtain ⟨h5,l5⟩ := prev_odd hq (by omega) h6
  obtain ⟨h4,l4⟩ := prev_odd hp (by omega) h5
  obtain ⟨h3,l3⟩ := prev_odd hr (by omega) h4
  obtain ⟨h2,l2⟩ := prev_odd hs₀ (by omega) h3
  obtain ⟨h1,l1⟩ := prev_odd ht (by omega) h2
  obtain ⟨_,l0⟩ := prev_odd hu (by omega) h1
  have base : 693 ≤ core d e := Nat.mul_le_mul
    (Nat.mul_le_mul_left (3^2) (first_power (i:=d) (by decide : Nat.Prime 7)))
    (first_power (i:=e) (by decide : Nat.Prime 11))
  exact small.not_ge (le_trans (by decide : 10^21 ≤ 693*31^2*31^2*31^2*31^2*31^2*31^2*31^2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base l0) l1) l2) l3) l4) l5) l6))

private theorem prime_cop {p : ℕ} (hp : p.Prime) (pl : 31 ≤ p) (e : ℕ) : Nat.Coprime 13 (p^e) := by
  apply Nat.Coprime.pow_right
  refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr ?_
  intro h
  exact (by omega : 13 < p).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)

set_option maxHeartbeats 650000 in
private theorem permitted {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (d7 : d < 1) (uu : u ≤ 31) (tu : t ≤ 37) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+6 ≤ t)
    (hs₀ : s.Prime) (ts : t+24 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (eq : coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) = 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) + z) : allowed z := by
  have ev := even_sigma hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw small
  have c0 : Nat.Coprime 13 (core d e) := Nat.Coprime.mul_right
    (Nat.Coprime.mul_right (by decide : Nat.Coprime 13 (3^2))
      ((by decide : Nat.Coprime 13 7).pow_right (d+1)))
    ((by decide : Nat.Coprime 13 11).pow_right (e+1))
  have c1 := c0.mul_right (prime_cop hu (by omega) (a+1))
  have c2 := c1.mul_right (prime_cop ht (by omega) (b+1))
  have c3 := c2.mul_right (prime_cop hs₀ (by omega) (c+1))
  have c4 := c3.mul_right (prime_cop hr (by omega) (h+1))
  have c5 := c4.mul_right (prime_cop hp (by omega) (i+1))
  have c6 := c5.mul_right (prime_cop hq (by omega) (j+1))
  have c7 := c6.mul_right (prime_cop hw₀ (by omega) (l+1))
  have n13 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mp c7
  have dc : 13 ∣ coef d e := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have ds : 13 ∣ coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) :=
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _) _) _) _) _)
  have denied := no_small d7 uu tu hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw small eq
  exact allow_of eq ev n13 ds denied

set_option maxHeartbeats 900000 in
private theorem not_weird {d e a b c h i j l u t s r p q w : ℕ}
    (d7 : d < 1) (uu : u ≤ 31) (tu : t ≤ 37) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+6 ≤ t)
    (hs₀ : s.Prime) (ts : t+24 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (hw : Nat.Weird (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)))
    (hd : ∀ x ∈ (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors, x.Deficient) : False := by
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  have u₀ := hu.pos
  have t₀ := ht.pos
  have s₀ := hs₀.pos
  have r₀ := hr.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  have w₀ := hw₀.pos
  have dv : 693*u*t*s*r*p*q*w ∣ n := by
    unfold n
    rw [factor_size]; exact dvd_mul_right ..
  have le := Nat.le_of_dvd hw.pos dv
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have fact : ∑ x ∈ n.divisors, x =
      coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
    unfold n
    rw [(cw.pow_right (l+1)).sum_divisors_mul,
        (cq.pow_right (j+1)).sum_divisors_mul,
        (cp.pow_right (i+1)).sum_divisors_mul,
        (cr.pow_right (h+1)).sum_divisors_mul,
        (cs.pow_right (c+1)).sum_divisors_mul,
        (ct.pow_right (b+1)).sum_divisors_mul,
        (cu.pow_right (a+1)).sum_divisors_mul,
        geom_eq hu, geom_eq ht, geom_eq hs₀, geom_eq hr, geom_eq hp, geom_eq hq, geom_eq hw₀,core_sum]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have ab : 2*n < ∑ x ∈ n.divisors, x := by omega
  rw [fact] at ab
  have cov := scale hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw (le.trans_lt hs) ab
  have bound : z+1 ≤ 480*7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by
    have pos : 0 < core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) := by unfold core; positivity
    have ub := upper pos hw₀ cw hd excess
    unfold core at ub
    refine ub.trans ?_
    calc
      _ = (2*693)*(7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := by ring
      _ ≤ (480*w)*(7^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ok := permitted d7 uu tu hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hs (fact.symm.trans excess)
  obtain ⟨T,hT,eT⟩ := cov (z+1) bound ok
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  change (∑ x ∈ n.properDivisors \ T, x) + ∑ x ∈ T, x = ∑ x ∈ n.properDivisors, x at hh
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.OddWeird693At3137Fixed

open OMA.OddWeird693At3137Fixed

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  change closes [(3,2,true),(7,1,true),(11,1,false),(31,1,false),(37,1,false)] 61 5
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨s,c⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨r,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,j⟩,⟨w,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ts, _, hs₀, _, hc, sr, _, hr, _, hh,
      rp, _, hp, _, hi, pq, _, hq, _, hj, qw, _, hw₀, _, hl, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_,rfl,hx₂⟩ := fixed_slot hx₁
  obtain ⟨e,_,rfl,hx₃⟩ := free_slot hx₂
  obtain ⟨a,_,rfl,hx₄⟩ := free_slot hx₃
  obtain ⟨b,_,rfl,hx₅⟩ := free_slot hx₄
  obtain rfl := List.forall₂_nil_left_iff.mp hx₅
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird (u:=31) (t:=37) (by decide : 0 < 1) le_rfl le_rfl (by decide) le_rfl (by decide) le_rfl
    hs₀ ts hr sr hp rp hq pq hw₀ qw (d:=0) (e:=e) (a:=a) (b:=b) (c:=c) (h:=h)
    (i:=i) (j:=j) (l:=l) hs hw hd
