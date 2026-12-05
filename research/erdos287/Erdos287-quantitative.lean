module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Card

public section

/-! Finite bounds for the exact cardinality in Erdős 287, prime-variant R1.H2.R2.H2. -/
namespace Erdos287QuantitativeIntervals
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def witnessList : List ℕ := [
  1, 3, 5, 6, 13, 16, 23, 26, 33, 35, 38, 45, 51, 55, 56, 61,
  63, 73, 83, 91, 96, 100, 101, 103, 110, 115, 121, 135, 138, 146, 156, 161,
  166, 168, 178, 195, 206, 213, 216, 233, 238, 243, 255, 268, 271, 276, 293, 311,
  335, 338, 348, 355, 356, 363, 370, 380, 385, 411, 423, 425, 426, 436, 451, 453,
  465, 475, 503, 506, 510, 511, 518, 528, 530, 531, 553, 555, 565, 583, 588, 601,
  616, 618, 623, 628, 646, 661, 671, 675, 685, 693, 696, 705, 710, 723, 726, 741,
  751, 761, 765, 770, 773, 800, 805, 810, 818, 825, 831, 861, 863, 871, 903, 905,
  913, 926, 930, 943, 958, 973, 975, 1006, 1013, 1020, 1025, 1035, 1036, 1038, 1045, 1046,
  1050, 1060, 1063, 1070, 1071, 1091, 1115, 1118, 1140, 1160, 1161, 1203, 1216, 1228, 1235, 1251,
  1256, 1260, 1270, 1273, 1280, 1281, 1311, 1325, 1336, 1361, 1365, 1368, 1381, 1386, 1388, 1410,
  1420, 1421, 1423, 1438, 1441, 1448, 1490, 1501, 1508, 1511, 1515, 1518, 1521, 1525, 1526, 1533,
  1540, 1546, 1553, 1566, 1603, 1620, 1623, 1643, 1650, 1651, 1655, 1696, 1711, 1720, 1738, 1750,
  1755, 1766, 1773, 1776, 1798, 1805, 1806, 1818, 1841, 1875, 1881, 1885, 1916, 1921, 1931, 1963,
  1973, 1981, 1993, 2008, 2035, 2040, 2065, 2070, 2086, 2096, 2103, 2130, 2138, 2161, 2168, 2191,
  2193, 2203, 2208, 2235, 2236, 2240, 2246, 2256, 2271, 2278, 2280, 2288, 2333, 2338, 2358, 2366,
  2401, 2403, 2410, 2425, 2456, 2470, 2515, 2520, 2543, 2546, 2548, 2553, 2555, 2558, 2565, 2571,
  2590, 2603, 2610, 2611, 2613, 2623, 2631, 2656, 2665, 2681, 2698, 2708, 2711, 2736, 2753, 2775,
  2788, 2791, 2813, 2830, 2838, 2851, 2856, 2865, 2876, 2908, 2915, 2943, 2960, 2973, 2998, 3008,
  3020, 3036, 3038, 3066, 3073, 3075, 3076, 3106, 3110, 3113, 3131, 3143, 3163, 3190, 3205, 3236,
  3246, 3248, 3268, 3281, 3283, 3311, 3341, 3348, 3351, 3391, 3401, 3418, 3435, 3440, 3451, 3468,
  3491, 3505, 3528, 3531, 3566, 3580, 3593, 3598, 3600, 3610, 3631, 3633, 3636, 3643, 3671, 3675,
  3685, 3688, 3691, 3741, 3755, 3778, 3786, 3790, 3796, 3801, 3820, 3835, 3845, 3855, 3905, 3916,
  3918, 3930, 3946, 3960, 3961, 3971, 3976, 3978, 3983, 3988, 4010, 4016, 4028, 4056, 4063, 4065,
  4086, 4105, 4116, 4118, 4133, 4140, 4163, 4185, 4195, 4198, 4235, 4241, 4263, 4268, 4270, 4290,
  4293, 4303, 4338, 4340, 4353, 4360, 4371, 4375, 4401, 4405, 4413, 4423, 4426, 4440, 4450, 4493,
  4510, 4511, 4515, 4518, 4535, 4543, 4545, 4556, 4560, 4581, 4588, 4615, 4625, 4636, 4653, 4660,
  4661, 4671, 4675, 4676, 4683, 4700, 4703, 4725, 4731, 4735, 4738, 4741, 4756, 4758, 4766, 4770,
  4781, 4788, 4821, 4846, 4868, 4870, 4878, 4881, 4891, 4921, 4933, 4935, 4940, 4945, 4986, 5018,
  5028, 5031, 5053, 5061, 5078, 5088, 5096, 5105, 5108, 5130, 5138, 5140, 5143, 5155, 5178, 5206,
  5208, 5211, 5221, 5231, 5276, 5283, 5295, 5308, 5315, 5326, 5346, 5353, 5365, 5376, 5393, 5431,
  5441, 5451, 5453, 5458, 5463, 5473, 5490, 5525, 5530, 5550, 5558, 5571, 5581, 5588, 5596, 5606,
  5623, 5628, 5645, 5648, 5661, 5666, 5676, 5690, 5710, 5728, 5750, 5756, 5788, 5791, 5808, 5823,
  5843, 5848, 5858, 5875, 5885, 5910, 5915, 5936, 5945, 5946, 5966, 5985, 6006, 6040, 6051, 6075,
  6078, 6095, 6118, 6123, 6130, 6141, 6173, 6193, 6198, 6226, 6251, 6261, 6265, 6310, 6316, 6326,
  6361, 6380, 6383, 6396, 6428, 6470, 6513, 6516, 6523, 6573, 6575, 6611, 6613, 6628, 6638, 6641,
  6650, 6656, 6673, 6681, 6685, 6706, 6725, 6726, 6743, 6751, 6765, 6793, 6803, 6821, 6835, 6846,
  6855, 6880, 6915, 6923, 6935, 6936, 6953, 6968, 6975, 6981, 7010, 7026, 7056, 7058, 7066, 7076,
  7108, 7111, 7121, 7143, 7161, 7196, 7201, 7265, 7271, 7278, 7285, 7286, 7293, 7296, 7331, 7343,
  7348, 7353, 7355, 7376, 7395, 7408, 7416, 7441, 7486, 7493, 7510, 7590, 7615, 7616, 7626, 7663,
  7670, 7713, 7730, 7735, 7741, 7745, 7758, 7761, 7791, 7803, 7826, 7836, 7843, 7856, 7860, 7870,
  7881, 7898, 7903, 7916, 7938, 7943, 7950, 7965, 7968, 7976, 7978, 8008, 8013, 8015, 8041, 8043,
  8081, 8090, 8098, 8125, 8130, 8148, 8151, 8168, 8228, 8246, 8273, 8298, 8305, 8323, 8346, 8353,
  8385, 8430, 8431, 8433, 8441, 8445, 8461, 8470, 8498, 8500, 8505, 8510, 8518, 8525, 8528, 8533,
  8536, 8540, 8570, 8573, 8613, 8631, 8638, 8651, 8665, 8671, 8676, 8680, 8706, 8731, 8771, 8773,
  8801, 8806, 8826, 8833, 8836, 8858, 8860, 8878, 8896, 8900, 8913, 8921, 8925, 8928, 8965, 8976,
  8980, 8981, 9025, 9046, 9053, 9100, 9113, 9120, 9121, 9133, 9158, 9168, 9186, 9203, 9215, 9235,
  9240, 9268, 9303, 9308, 9331, 9355, 9358, 9385, 9418, 9445, 9463, 9506, 9516, 9523, 9550, 9555,
  9576, 9581, 9588, 9593, 9600, 9630, 9638, 9641, 9665, 9676, 9688, 9691, 9695, 9705, 9736, 9740,
  9746, 9761, 9781, 9795, 9798, 9820, 9838, 9851, 9858, 9890, 9893, 9936, 9963, 9968, 9981, 10015,
  10023, 10048, 10055, 10110, 10113, 10121, 10135, 10160, 10171, 10230, 10236, 10260, 10268, 10281, 10286, 10288,
  10303, 10313, 10318, 10321, 10331, 10335, 10391, 10478, 10495, 10533, 10535, 10540, 10541, 10561, 10565, 10590,
  10608, 10621, 10633, 10640, 10695, 10698, 10705, 10706, 10730, 10813, 10820, 10821, 10825, 10828, 10835, 10838,
  10850, 10873, 10876, 10906, 10913, 10920]

/-- The parameter set in R1.H2.R2.H2, with the original endpoints. -/
def pairSet (N : ℕ) : Finset ℕ := (range (N+1)).filter (fun k =>
  (6*k+1).Prime ∧ (12*k+1).Prime ∧ N ≤ 12*k+1 ∧ 6*k+1 ≤ N)

def Threshold (h N : ℕ) : Prop := (N:ℝ)/h ≤ ((pairSet N).card:ℝ) * Real.log N ^ 2

private def common (a b : ℕ) : Finset ℕ := witnessList.toFinset.filter
  (fun k => b ≤ 12*k+1 ∧ 6*k+1 ≤ a)

private lemma witnesses_nodup : witnessList.Nodup := by
  have hc : witnessList.IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp hc).nodup

private lemma common_card (a b : ℕ) : (common a b).card =
    witnessList.countP (fun k => decide (b ≤ 12*k+1 ∧ 6*k+1 ≤ a)) :=
  List.Nodup.card_eq_countP witnesses_nodup

private def smallPrimeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private lemma smallPrimeTest_iff {n : ℕ} : smallPrimeTest n = true ↔ n.Prime := by
  simp only [smallPrimeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.prime_def_le_sqrt, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hn, H⟩
    exact ⟨hn, fun d hd hs => (H d (by omega)).resolve_left (by omega)⟩
  · rintro ⟨hn, H⟩
    refine ⟨hn, fun d hd => ?_⟩
    by_cases h : d < 2
    · exact Or.inl h
    · exact Or.inr (H d (by omega) (by omega))

private def trialFactorial : ℕ := 188951743757027941388901428186151043994923380023152790658381719056910327699992002255502167763060772010960201071511232339761463729665587685183240764042254044735809907839325161355397346766742743220804206872456044970999740674500210792623555178693327533533884436048272129651642279713689957518307178159066228537401672999409298485687979382226456668683172726168903736921782326333662629635991728723358005930805897268174423363917934940531465671985971141386041612589324724641173773627495039772226914120123473487040092840865126444075258099691374059796318482738683825780923914322181665259587070071526052846243123691772715538988449803883358533036610812552726773601990762940341263363016642002272911360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private lemma trialFactorial_eq : trialFactorial = Nat.factorial 363 := by decide +kernel

private def euclideanGcd : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => Nat.gcd a b
  | _+1, 0, b => b
  | fuel+1, a+1, b => euclideanGcd fuel (b % (a+1)) (a+1)

private lemma euclideanGcd_eq (fuel a b : ℕ) : euclideanGcd fuel a b = a.gcd b := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => simp [euclideanGcd]
    | succ a => exact (ih _ _).trans (Nat.gcd_rec _ _).symm

private def primeTest (n : ℕ) : Bool :=
  if 363 < n ∧ n < 364*364 then decide (euclideanGcd 40 n trialFactorial = 1)
  else smallPrimeTest n

private lemma primeTest_iff {n : ℕ} : primeTest n = true ↔ n.Prime := by
  by_cases hn : 363 < n ∧ n < 364*364
  · rw [primeTest,if_pos hn,decide_eq_true_eq,euclideanGcd_eq,trialFactorial_eq,← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro hc
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega,fun d hd hs hdiv => ?_⟩
      have hcap := Nat.sqrt_lt.mpr hn.2
      have hfac : d ∣ Nat.factorial 363 := Nat.dvd_factorial (by omega) (by omega)
      have hdvd := Nat.dvd_gcd hdiv hfac
      rw [hc.gcd_eq_one] at hdvd
      have he := Nat.dvd_one.mp hdvd
      omega
    · exact fun hp => hp.coprime_factorial_of_lt hn.1
  · rw [primeTest,if_neg hn,smallPrimeTest_iff]

private def fastSet (N : ℕ) : Finset ℕ := (range (N+1)).filter (fun k =>
  N ≤ 12*k+1 ∧ 6*k+1 ≤ N ∧ primeTest (6*k+1) = true ∧ primeTest (12*k+1) = true)

private lemma fastSet_eq (N : ℕ) : fastSet N = pairSet N := by
  ext k
  simp only [fastSet, pairSet, mem_filter, primeTest_iff]
  tauto

private def pairTest (k : ℕ) : Bool := primeTest (6*k+1) && primeTest (12*k+1)

private lemma allWitnesses : witnessList.all pairTest = true := by decide +kernel

private lemma witnesses_valid : ∀ k ∈ witnessList.toFinset, (6*k+1).Prime ∧ (12*k+1).Prime := by
  intro k hk
  simpa only [pairTest, Bool.and_eq_true, primeTest_iff] using List.all_eq_true.mp allWitnesses k (List.mem_toFinset.mp hk)

private lemma common_subset {a b N : ℕ} (hlo : a ≤ N) (hhi : N ≤ b) : common a b ⊆ pairSet N := by
  intro k hk
  obtain ⟨hl, hp, hq⟩ := mem_filter.mp hk
  obtain ⟨hq',hp'⟩ := witnesses_valid k hl
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), hq',hp',by omega,by omega⟩

private lemma log_two_bounds : (2/3 : ℝ) ≤ Real.log 2 ∧ Real.log 2 < 7/10 := by
  have ha := Real.log_le_log (by norm_num : (0:ℝ) < (21/20 : ℝ)^14)
    (by norm_num : (21/20 : ℝ)^14 ≤ 2)
  rw [Real.log_pow] at ha
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 21/20)
  have hc := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < (101/100:ℝ)^70)
  rw [Real.log_pow] at hc
  have hd := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101/100)
  norm_num1 at ha hb hc hd
  constructor <;> linarith

private def numerator (a e : ℕ) := 2*e*a+3*(a-2^e)

private lemma numerator_le {a e N : ℕ} (ha : 0 < a) (he : 2^e ≤ a) (hN : a ≤ N) :
    (numerator a e : ℝ) ≤ (3*(a:ℝ))*Real.log N := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have hw : (0:ℝ) < (2:ℝ)^e := by positivity
  have H := Real.one_sub_inv_le_log_of_pos (div_pos hp hw)
  rw [Real.log_div hp.ne' hw.ne', Real.log_pow, inv_div] at H
  have H' := mul_le_mul_of_nonneg_left H hp.le
  have hdiv : (a:ℝ) * (1-(2:ℝ)^e/a) = (a:ℝ)-(2:ℝ)^e := by field_simp
  rw [hdiv] at H'
  have h2 := mul_le_mul_of_nonneg_left log_two_bounds.1 (by positivity : 0 ≤ (e:ℝ)*(a:ℝ))
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log hp (show (a:ℝ) ≤ (N:ℝ) by exact_mod_cast hN)) hp.le
  unfold numerator
  push_cast [Nat.cast_sub he]
  nlinarith only [H',h2,h3]

private theorem block_valid {h a b e : ℕ} (hh : 0 < h) (ha : 0 < a) (he : 2^e ≤ a)
    (cert : b * (3*a)^2 ≤ h*(common a b).card*(numerator a e)^2)
    (N : ℕ) (hlo : a ≤ N) (hhi : N ≤ b) : Threshold h N := by
  have H : (b:ℝ)*(3*(a:ℝ))^2 ≤ (h:ℝ)*((common a b).card:ℝ)*(numerator a e:ℝ)^2 := by
    exact_mod_cast cert
  have hc : ((common a b).card:ℝ) ≤ (pairSet N).card := by exact_mod_cast card_le_card (common_subset hlo hhi)
  have hu := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ h)
  have hr := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ numerator a e) (numerator_le ha he hlo) 2
  have hs : (N:ℝ)*(3*(a:ℝ))^2 ≤ (((pairSet N).card:ℝ)*Real.log N^2*(h:ℝ))*(3*(a:ℝ))^2 := calc
    _ ≤ (b:ℝ)*(3*(a:ℝ))^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (sq_nonneg _)
    _ ≤ _ := H
    _ ≤ (h:ℝ)*((pairSet N).card:ℝ)*((3*(a:ℝ))*Real.log N)^2 := mul_le_mul hu hr (sq_nonneg _) (by positivity)
    _ = _ := by ring
  have hapos : (0:ℝ) < a := by exact_mod_cast ha
  exact (div_le_iff₀ (by exact_mod_cast hh : (0:ℝ) < h)).mpr (le_of_mul_le_mul_right hs (by positivity : (0:ℝ)<(3*(a:ℝ))^2))

/-- Exactly two pairs occur at 198, the preceding failure of the one-third bound. -/
theorem one_third_fails_at_198 : ¬ Threshold 3 198 := by
  have hc : (pairSet 198).card = 2 := by rw [← fastSet_eq]; decide +kernel
  have hu := Real.log_le_log (by norm_num : (0:ℝ)<198) (by norm_num : (198:ℝ) ≤ 2^8)
  rw [Real.log_pow] at hu
  norm_num1 at hu
  have h0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 198)
  have hlt : Real.log 198 < (28/5 : ℝ) := by linarith only [hu,log_two_bounds.2]
  have hs := pow_le_pow_left₀ h0 hlt.le 2
  unfold Threshold
  rw [hc]
  norm_num1 at hs ⊢
  linarith

theorem one_sixth_fails_at_78 : ¬ Threshold 6 78 := by
  have hc : (pairSet 78).card = 0 := by rw [← fastSet_eq]; decide +kernel
  unfold Threshold
  rw [hc]
  norm_num

theorem one_third_through_65536 (N : ℕ) (hlo : 199 ≤ N) (hhi : N ≤ 65536) : Threshold 3 N := by
  by_cases hh2557 : N ≤ 2557
  ·
    by_cases hh733 : N ≤ 733
    ·
      by_cases hh351 : N ≤ 351
      ·
        by_cases hh227 : N ≤ 227
        ·
          exact block_valid (h := 3) (a := 199) (b := 227) (e := 7) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          by_cases hh277 : N ≤ 277
          ·
            exact block_valid (h := 3) (a := 228) (b := 277) (e := 7) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 278) (b := 351) (e := 8) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
      ·
        by_cases hh457 : N ≤ 457
        ·
          exact block_valid (h := 3) (a := 352) (b := 457) (e := 8) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          by_cases hh600 : N ≤ 600
          ·
            exact block_valid (h := 3) (a := 458) (b := 600) (e := 8) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 601) (b := 733) (e := 9) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
    ·
      by_cases hh1453 : N ≤ 1453
      ·
        by_cases hh997 : N ≤ 997
        ·
          exact block_valid (h := 3) (a := 734) (b := 997) (e := 9) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          by_cases hh1237 : N ≤ 1237
          ·
            exact block_valid (h := 3) (a := 998) (b := 1237) (e := 9) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 1238) (b := 1453) (e := 10) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
      ·
        by_cases hh1993 : N ≤ 1993
        ·
          by_cases hh1745 : N ≤ 1745
          ·
            exact block_valid (h := 3) (a := 1454) (b := 1745) (e := 10) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 1746) (b := 1993) (e := 10) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          by_cases hh2137 : N ≤ 2137
          ·
            exact block_valid (h := 3) (a := 1994) (b := 2137) (e := 10) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 2138) (b := 2557) (e := 11) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
  ·
    by_cases hh12637 : N ≤ 12637
    ·
      by_cases hh4621 : N ≤ 4621
      ·
        by_cases hh3064 : N ≤ 3064
        ·
          exact block_valid (h := 3) (a := 2558) (b := 3064) (e := 11) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          by_cases hh3733 : N ≤ 3733
          ·
            exact block_valid (h := 3) (a := 3065) (b := 3733) (e := 11) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 3734) (b := 4621) (e := 11) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
      ·
        by_cases hh7753 : N ≤ 7753
        ·
          by_cases hh6122 : N ≤ 6122
          ·
            exact block_valid (h := 3) (a := 4622) (b := 6122) (e := 12) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 6123) (b := 7753) (e := 12) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          by_cases hh9817 : N ≤ 9817
          ·
            exact block_valid (h := 3) (a := 7754) (b := 9817) (e := 12) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 9818) (b := 12637) (e := 13) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
    ·
      by_cases hh25153 : N ≤ 25153
      ·
        by_cases hh16103 : N ≤ 16103
        ·
          exact block_valid (h := 3) (a := 12638) (b := 16103) (e := 13) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          by_cases hh19876 : N ≤ 19876
          ·
            exact block_valid (h := 3) (a := 16104) (b := 19876) (e := 13) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 19877) (b := 25153) (e := 14) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
      ·
        by_cases hh42507 : N ≤ 42507
        ·
          by_cases hh31778 : N ≤ 31778
          ·
            exact block_valid (h := 3) (a := 25154) (b := 31778) (e := 14) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 31779) (b := 42507) (e := 14) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          by_cases hh55837 : N ≤ 55837
          ·
            exact block_valid (h := 3) (a := 42508) (b := 55837) (e := 15) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
          ·
            exact block_valid (h := 3) (a := 55838) (b := 65536) (e := 15) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)

theorem one_sixth_through_65536 (N : ℕ) (hlo : 79 ≤ N) (hhi : N ≤ 65536) : Threshold 6 N := by
  by_cases hh2557 : N ≤ 2557
  ·
    by_cases hh421 : N ≤ 421
    ·
      by_cases hh157 : N ≤ 157
      ·
        by_cases hh105 : N ≤ 105
        ·
          exact block_valid (h := 6) (a := 79) (b := 105) (e := 6) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          exact block_valid (h := 6) (a := 106) (b := 157) (e := 6) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
      ·
        by_cases hh277 : N ≤ 277
        ·
          exact block_valid (h := 6) (a := 158) (b := 277) (e := 7) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          exact block_valid (h := 6) (a := 278) (b := 421) (e := 8) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
    ·
      by_cases hh1153 : N ≤ 1153
      ·
        by_cases hh661 : N ≤ 661
        ·
          exact block_valid (h := 6) (a := 422) (b := 661) (e := 8) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          exact block_valid (h := 6) (a := 662) (b := 1153) (e := 9) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
      ·
        by_cases hh1657 : N ≤ 1657
        ·
          exact block_valid (h := 6) (a := 1154) (b := 1657) (e := 10) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          exact block_valid (h := 6) (a := 1658) (b := 2557) (e := 10) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
  ·
    by_cases hh15361 : N ≤ 15361
    ·
      by_cases hh6251 : N ≤ 6251
      ·
        by_cases hh4057 : N ≤ 4057
        ·
          exact block_valid (h := 6) (a := 2558) (b := 4057) (e := 11) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          exact block_valid (h := 6) (a := 4058) (b := 6251) (e := 11) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
      ·
        by_cases hh9661 : N ≤ 9661
        ·
          exact block_valid (h := 6) (a := 6252) (b := 9661) (e := 12) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          exact block_valid (h := 6) (a := 9662) (b := 15361) (e := 13) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
    ·
      by_cases hh36219 : N ≤ 36219
      ·
        by_cases hh23524 : N ≤ 23524
        ·
          exact block_valid (h := 6) (a := 15362) (b := 23524) (e := 13) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          exact block_valid (h := 6) (a := 23525) (b := 36219) (e := 14) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
      ·
        by_cases hh57241 : N ≤ 57241
        ·
          exact block_valid (h := 6) (a := 36220) (b := 57241) (e := 15) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)
        ·
          exact block_valid (h := 6) (a := 57242) (b := 65536) (e := 15) (by decide) (by decide) (by decide) (by rw [common_card]; decide +kernel) N (by omega) (by omega)

#print axioms one_third_through_65536
#print axioms one_sixth_through_65536
#print axioms one_third_fails_at_198
#print axioms one_sixth_fails_at_78
end Erdos287QuantitativeIntervals
