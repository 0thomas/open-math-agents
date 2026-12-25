import OMAReductions.R_oeis_a113604_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `oeis-a113604.R1.H2.R1.H3.R1.H1`

Verifies that for every `1000 < n ≤ 2000` not divisible by `3`, some iterate `f^[k] n`
(`k ≤ 27`, `≤ 2141`) is prime, certified via explicit concrete trajectories (zero nested
thunks), depth-6 binary trial division, and 40 chunk-25 `decide` lemmas.
-/

namespace OMA.P_oeis_a113604_R1_H2_R1_H3_R1_H1

open OMA.S_oeis_a113604

private def noDivBin (n : ℕ) : ℕ → ℕ → Bool
  | 0, k => decide (n < k * k) || decide (n % k ≠ 0)
  | d + 1, lo => if n < lo * lo then true else noDivBin n d lo && noDivBin n d (lo + 2 ^ d)

private lemma noDivBin_sound (n : ℕ) : ∀ d lo, noDivBin n d lo = true →
    ∀ x, lo ≤ x → x < lo + 2 ^ d → n < x * x ∨ n % x ≠ 0
  | 0, lo, h, x, h1, h2 => by
    have hx : x = lo := by omega
    subst hx
    simp only [noDivBin, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h
  | d + 1, lo, h, x, h1, h2 => by
    simp only [noDivBin] at h
    by_cases hlt : n < lo * lo
    · left
      have hmul : lo * lo ≤ x * x := Nat.mul_le_mul h1 h1
      omega
    · rw [if_neg hlt, Bool.and_eq_true] at h
      by_cases hmid : x < lo + 2 ^ d
      · exact noDivBin_sound n d lo h.1 x h1 hmid
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
        exact noDivBin_sound n d (lo + 2 ^ d) h.2 x (by omega) (by omega)

private def isPrimeBin (d n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < (2 ^ d + 2) ^ 2) && noDivBin n d 2

private lemma isPrimeBin_sound (d n : ℕ) (h : isPrimeBin d n = true) : n.Prime := by
  simp only [isPrimeBin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hbound⟩, hnd⟩ := h
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmlt : n.minFac < 2 + 2 ^ d := by
    by_contra hge
    have hmul : (2 ^ d + 2) * (2 ^ d + 2) ≤ n.minFac * n.minFac :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hbound
    omega
  have hmdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases noDivBin_sound n d 2 hnd n.minFac hm.two_le hmlt with hlt | hne
  · omega
  · exact hne hmdvd

private def digSumF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k => if k = 0 then 0 else k % 10 + digSumF fuel (k / 10)

private lemma digSumF_eq : ∀ fuel k, k < 10 ^ fuel → digSumF fuel k = (Nat.digits 10 k).sum
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [digSumF, Nat.digits_zero]
  | fuel + 1, k, hk => by
    by_cases h0 : k = 0
    · subst h0
      simp [digSumF, Nat.digits_zero]
    · have hpos : 0 < k := Nat.pos_of_ne_zero h0
      have hdiv : k / 10 < 10 ^ fuel := by
        rw [pow_succ] at hk
        omega
      rw [digSumF, if_neg h0, Nat.digits_def' (by omega : 1 < 10) hpos, List.sum_cons,
        digSumF_eq fuel (k / 10) hdiv]

private def fFast (k : ℕ) : ℕ := k + digSumF 5 k

private lemma fFast_eq (k : ℕ) (hk : k < 100000) : fFast k = f k := by
  unfold fFast f
  rw [digSumF_eq 5 k (by norm_num; omega)]

private def checkTraj : ℕ → List ℕ → Bool
  | cur, [] => isPrimeBin 6 cur
  | cur, nxt :: rest =>
    decide (cur < 100000) && decide (fFast cur = nxt) && checkTraj nxt rest

private lemma checkTraj_sound : ∀ seq cur, checkTraj cur seq = true →
    (f^[seq.length] cur).Prime
  | [], cur, h => isPrimeBin_sound 6 cur h
  | nxt :: rest, cur, h => by
    simp only [checkTraj, Bool.and_eq_true, decide_eq_true_eq] at h
    have hf : f cur = nxt := by rw [← fFast_eq cur h.1.1]; exact h.1.2
    simp only [List.length_cons]
    rw [Function.iterate_succ_apply, hf]
    exact checkTraj_sound rest nxt h.2

private def checkChunk (base : ℕ) : List (List ℕ) → Bool
  | [] => true
  | seq :: rest => (decide (base % 3 = 0) || checkTraj base seq) && checkChunk (base + 1) rest

private lemma checkChunk_sound : ∀ (L : List (List ℕ)) (base : ℕ), checkChunk base L = true →
    ∀ n, base ≤ n → n < base + L.length → n % 3 ≠ 0 → ∃ k, (f^[k] n).Prime
  | [], base, _, n, _, hhi, _ => by simp at hhi; omega
  | seq :: rest, base, h, n, hlo, hhi, h3 => by
    simp only [checkChunk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_cases hnb : n = base
    · subst hnb
      rcases h.1 with h0 | hs
      · exact absurd h0 h3
      · exact ⟨seq.length, checkTraj_sound seq n hs⟩
    · exact checkChunk_sound rest (base + 1) h.2 n (by omega) (by simp at hhi; omega) h3

private def chunk0 : List (List ℕ) :=
  [[1003, 1007, 1015, 1022, 1027, 1037, 1048, 1061], [], [1007, 1015, 1022, 1027, 1037, 1048, 1061], [1009], [], [1013], [1015, 1022, 1027, 1037, 1048, 1061], [], [], [1012, 1016, 1024, 1031], [], [1016, 1024, 1031], [], [], [1022, 1027, 1037, 1048, 1061], [1024, 1031], [], [1028, 1039], [], [], [], [1027, 1037, 1048, 1061], [], [1031], [1033]]
private lemma chunk0_len : chunk0.length = 25 := rfl
private lemma chunk0_ok : checkChunk 1001 chunk0 = true := by decide
private def chunk1 : List (List ℕ) :=
  [[], [1037, 1048, 1061], [1039], [], [1034, 1042, 1049], [], [], [], [1042, 1049], [], [1046, 1057, 1070, 1078, 1094, 1108, 1118, 1129], [1048, 1061], [], [], [1045, 1055, 1066, 1079, 1096, 1112, 1117], [], [1049], [1051], [], [1055, 1066, 1079, 1096, 1112, 1117], [1057, 1070, 1078, 1094, 1108, 1118, 1129], [], [1061], [], []]
private lemma chunk1_len : chunk1.length = 25 := rfl
private lemma chunk1_ok : checkChunk 1026 chunk1 = true := by decide
private def chunk2 : List (List ℕ) :=
  [[], [1060, 1067, 1081, 1091], [], [1064, 1075, 1088, 1105, 1112, 1117], [1066, 1079, 1096, 1112, 1117], [], [1070, 1078, 1094, 1108, 1118, 1129], [1072, 1082, 1093], [], [1067, 1081, 1091], [], [], [], [1075, 1088, 1105, 1112, 1117], [], [1079, 1096, 1112, 1117], [1081, 1091], [], [], [1078, 1094, 1108, 1118, 1129], [], [1082, 1093], [1084, 1097], [], [1088, 1105, 1112, 1117]]
private lemma chunk2_len : chunk2.length = 25 := rfl
private lemma chunk2_ok : checkChunk 1051 chunk2 = true := by decide
private def chunk3 : List (List ℕ) :=
  [[1090, 1100, 1102, 1106, 1114, 1121, 1126, 1136, 1147, 1160, 1168, 1184, 1198, 1217], [], [1094, 1108, 1118, 1129], [1096, 1112, 1117], [], [1091], [1093], [], [1097], [1099, 1118, 1129], [], [], [1105, 1112, 1117], [], [1100, 1102, 1106, 1114, 1121, 1126, 1136, 1147, 1160, 1168, 1184, 1198, 1217], [], [], [], [1108, 1118, 1129], [], [1112, 1117], [], [], [1118, 1129], [1102, 1106, 1114, 1121, 1126, 1136, 1147, 1160, 1168, 1184, 1198, 1217]]
private lemma chunk3_len : chunk3.length = 25 := rfl
private lemma chunk3_ok : checkChunk 1076 chunk3 = true := by decide
private def chunk4 : List (List ℕ) :=
  [[], [1106, 1114, 1121, 1126, 1136, 1147, 1160, 1168, 1184, 1198, 1217], [], [], [1112, 1117], [1114, 1121, 1126, 1136, 1147, 1160, 1168, 1184, 1198, 1217], [], [1118, 1129], [], [], [1115, 1123], [1117], [], [1121, 1126, 1136, 1147, 1160, 1168, 1184, 1198, 1217], [1123], [], [], [1129], [], [1124, 1132, 1139, 1153], [1126, 1136, 1147, 1160, 1168, 1184, 1198, 1217], [], [], [1132, 1139, 1153], []]
private lemma chunk4_len : chunk4.length = 25 := rfl
private lemma chunk4_ok : checkChunk 1101 chunk4 = true := by decide
private def chunk5 : List (List ℕ) :=
  [[1136, 1147, 1160, 1168, 1184, 1198, 1217], [1138, 1151], [], [], [1135, 1145, 1156, 1169, 1186, 1202, 1207, 1217], [], [1139, 1153], [1141, 1148, 1162, 1172, 1183, 1196, 1213], [], [1145, 1156, 1169, 1186, 1202, 1207, 1217], [1147, 1160, 1168, 1184, 1198, 1217], [], [1151], [1153], [], [1148, 1162, 1172, 1183, 1196, 1213], [1150, 1157, 1171], [], [1154, 1165, 1178, 1195, 1211, 1216, 1226, 1237], [1156, 1169, 1186, 1202, 1207, 1217], [], [1160, 1168, 1184, 1198, 1217], [1162, 1172, 1183, 1196, 1213], [], [1157, 1171]]
private lemma chunk5_len : chunk5.length = 25 := rfl
private lemma chunk5_ok : checkChunk 1126 chunk5 = true := by decide
private def chunk6 : List (List ℕ) :=
  [[], [], [], [1165, 1178, 1195, 1211, 1216, 1226, 1237], [], [1169, 1186, 1202, 1207, 1217], [1171], [], [1175, 1189, 1208, 1219, 1232, 1240, 1247, 1261, 1271, 1282, 1295, 1312, 1319], [1168, 1184, 1198, 1217], [], [1172, 1183, 1196, 1213], [], [], [1178, 1195, 1211, 1216, 1226, 1237], [1180, 1190, 1201], [], [1184, 1198, 1217], [1186, 1202, 1207, 1217], [], [], [1183, 1196, 1213], [], [1187], [1189, 1208, 1219, 1232, 1240, 1247, 1261, 1271, 1282, 1295, 1312, 1319]]
private lemma chunk6_len : chunk6.length = 25 := rfl
private lemma chunk6_ok : checkChunk 1151 chunk6 = true := by decide
private def chunk7 : List (List ℕ) :=
  [[], [1193], [1195, 1211, 1216, 1226, 1237], [], [1190, 1201], [], [], [1196, 1213], [1198, 1217], [], [1202, 1207, 1217], [], [], [1208, 1219, 1232, 1240, 1247, 1261, 1271, 1282, 1295, 1312, 1319], [1201], [], [1205, 1213], [], [], [1211, 1216, 1226, 1237], [1213], [], [1217], [1219, 1232, 1240, 1247, 1261, 1271, 1282, 1295, 1312, 1319], []]
private lemma chunk7_len : chunk7.length = 25 := rfl
private lemma chunk7_ok : checkChunk 1176 chunk7 = true := by decide
private def chunk8 : List (List ℕ) :=
  [[], [1207, 1217], [], [1211, 1216, 1226, 1237], [1213], [], [1217], [1219, 1232, 1240, 1247, 1261, 1271, 1282, 1295, 1312, 1319], [], [1214, 1222, 1229], [1216, 1226, 1237], [], [], [1222, 1229], [], [1226, 1237], [], [], [1232, 1240, 1247, 1261, 1271, 1282, 1295, 1312, 1319], [1225, 1235, 1246, 1259], [], [1229], [], [], [1235, 1246, 1259]]
private lemma chunk8_len : chunk8.length = 25 := rfl
private lemma chunk8_ok : checkChunk 1201 chunk8 = true := by decide
private def chunk9 : List (List ℕ) :=
  [[1237], [], [1241, 1249], [], [], [], [1240, 1247, 1261, 1271, 1282, 1295, 1312, 1319], [], [1244, 1255, 1268, 1285, 1301], [1246, 1259], [], [], [1252, 1262, 1273, 1286, 1303], [], [1247, 1261, 1271, 1282, 1295, 1312, 1319], [1249], [], [1253, 1264, 1277], [1255, 1268, 1285, 1301], [], [1259], [1261, 1271, 1282, 1295, 1312, 1319], [], [], [1258, 1274, 1288, 1307]]
private lemma chunk9_len : chunk9.length = 25 := rfl
private lemma chunk9_ok : checkChunk 1226 chunk9 = true := by decide
private def chunk10 : List (List ℕ) :=
  [[], [1262, 1273, 1286, 1303], [1264, 1277], [], [1268, 1285, 1301], [1270, 1280, 1291], [], [1274, 1288, 1307], [], [], [1271, 1282, 1295, 1312, 1319], [1273, 1286, 1303], [], [1277], [1279], [], [1283], [1285, 1301], [], [1280, 1291], [1282, 1295, 1312, 1319], [], [1286, 1303], [1288, 1307], []]
private lemma chunk10_len : chunk10.length = 25 := rfl
private lemma chunk10_ok : checkChunk 1251 chunk10 = true := by decide
private def chunk11 : List (List ℕ) :=
  [[1292, 1306, 1316, 1327], [], [], [], [1291], [], [1295, 1312, 1319], [], [], [1301], [1303], [], [1307], [], [], [], [1306, 1316, 1327], [], [1310, 1315, 1325, 1336, 1349, 1366, 1382, 1396, 1415, 1426, 1439], [1312, 1319], [], [], [1318, 1331, 1339, 1355, 1369, 1388, 1408, 1421, 1429], [], [1304, 1312, 1319]]
private lemma chunk11_len : chunk11.length = 25 := rfl
private lemma chunk11_ok : checkChunk 1276 chunk11 = true := by decide
private def chunk12 : List (List ℕ) :=
  [[], [], [], [1312, 1319], [], [1316, 1327], [], [], [1322, 1330, 1337, 1351, 1361], [1315, 1325, 1336, 1349, 1366, 1382, 1396, 1415, 1426, 1439], [], [1319], [1321], [], [1325, 1336, 1349, 1366, 1382, 1396, 1415, 1426, 1439], [1327], [], [1331, 1339, 1355, 1369, 1388, 1408, 1421, 1429], [], [], [], [1330, 1337, 1351, 1361], [], [1334, 1345, 1358, 1375, 1391, 1405, 1415, 1426, 1439], [1336, 1349, 1366, 1382, 1396, 1415, 1426, 1439]]
private lemma chunk12_len : chunk12.length = 25 := rfl
private lemma chunk12_ok : checkChunk 1301 chunk12 = true := by decide
private def chunk13 : List (List ℕ) :=
  [[], [], [1342, 1352, 1363, 1376, 1393, 1409], [], [1337, 1351, 1361], [1339, 1355, 1369, 1388, 1408, 1421, 1429], [], [1343, 1354, 1367], [1345, 1358, 1375, 1391, 1405, 1415, 1426, 1439], [], [1349, 1366, 1382, 1396, 1415, 1426, 1439], [1351, 1361], [], [1355, 1369, 1388, 1408, 1421, 1429], [1348, 1364, 1378, 1397, 1417, 1430, 1438, 1454, 1468, 1487], [], [1352, 1363, 1376, 1393, 1409], [1354, 1367], [], [1358, 1375, 1391, 1405, 1415, 1426, 1439], [1360, 1370, 1381], [], [1364, 1378, 1397, 1417, 1430, 1438, 1454, 1468, 1487], [1366, 1382, 1396, 1415, 1426, 1439], []]
private lemma chunk13_len : chunk13.length = 25 := rfl
private lemma chunk13_ok : checkChunk 1326 chunk13 = true := by decide
private def chunk14 : List (List ℕ) :=
  [[1361], [1363, 1376, 1393, 1409], [], [1367], [1369, 1388, 1408, 1421, 1429], [], [1373], [1375, 1391, 1405, 1415, 1426, 1439], [], [1370, 1381], [], [], [1376, 1393, 1409], [1378, 1397, 1417, 1430, 1438, 1454, 1468, 1487], [], [1382, 1396, 1415, 1426, 1439], [], [], [1388, 1408, 1421, 1429], [1381], [], [1385, 1402, 1409], [], [], [1391, 1405, 1415, 1426, 1439]]
private lemma chunk14_len : chunk14.length = 25 := rfl
private lemma chunk14_ok : checkChunk 1351 chunk14 = true := by decide
private def chunk15 : List (List ℕ) :=
  [[1393, 1409], [], [1397, 1417, 1430, 1438, 1454, 1468, 1487], [1399], [], [], [1396, 1415, 1426, 1439], [], [1400, 1405, 1415, 1426, 1439], [1402, 1409], [], [1406, 1417, 1430, 1438, 1454, 1468, 1487], [1408, 1421, 1429], [], [1403, 1411, 1418, 1432, 1442, 1453], [1405, 1415, 1426, 1439], [], [1409], [1411, 1418, 1432, 1442, 1453], [], [1415, 1426, 1439], [1417, 1430, 1438, 1454, 1468, 1487], [], [], [1405, 1415, 1426, 1439]]
private lemma chunk15_len : chunk15.length = 25 := rfl
private lemma chunk15_ok : checkChunk 1376 chunk15 = true := by decide
private def chunk16 : List (List ℕ) :=
  [[], [1409], [1411, 1418, 1432, 1442, 1453], [], [1415, 1426, 1439], [1417, 1430, 1438, 1454, 1468, 1487], [], [1421, 1429], [], [], [1418, 1432, 1442, 1453], [1420, 1427], [], [1424, 1435, 1448, 1465, 1481], [1426, 1439], [], [1430, 1438, 1454, 1468, 1487], [1432, 1442, 1453], [], [1427], [1429], [], [], [1435, 1448, 1465, 1481], []]
private lemma chunk16_len : chunk16.length = 25 := rfl
private lemma chunk16_ok : checkChunk 1401 chunk16 = true := by decide
private def chunk17 : List (List ℕ) :=
  [[1439], [], [], [], [1438, 1454, 1468, 1487], [], [1442, 1453], [], [], [1448, 1465, 1481], [1450, 1460, 1471], [], [1454, 1468, 1487], [], [], [1451], [1453], [], [1457, 1474, 1490, 1504, 1514, 1525, 1538, 1555, 1571], [1459], [], [], [1465, 1481], [], [1460, 1471]]
private lemma chunk17_len : chunk17.length = 25 := rfl
private lemma chunk17_ok : checkChunk 1426 chunk17 = true := by decide
private def chunk18 : List (List ℕ) :=
  [[], [], [], [1468, 1487], [], [1472, 1486, 1505, 1516, 1529, 1546, 1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1474, 1490, 1504, 1514, 1525, 1538, 1555, 1571], [], [], [1471], [], [1475, 1492, 1508, 1522, 1532, 1543], [1477, 1496, 1516, 1529, 1546, 1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1481], [1483], [], [1487], [1489], [], [], [1486, 1505, 1516, 1529, 1546, 1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1490, 1504, 1514, 1525, 1538, 1555, 1571], [1492, 1508, 1522, 1532, 1543]]
private lemma chunk18_len : chunk18.length = 25 := rfl
private lemma chunk18_ok : checkChunk 1451 chunk18 = true := by decide
private def chunk19 : List (List ℕ) :=
  [[], [1496, 1516, 1529, 1546, 1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1498, 1520, 1528, 1544, 1558, 1577, 1597], [], [1493], [], [], [], [1501, 1508, 1522, 1532, 1543], [], [1505, 1516, 1529, 1546, 1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [], [], [1504, 1514, 1525, 1538, 1555, 1571], [], [1508, 1522, 1532, 1543], [], [], [1514, 1525, 1538, 1555, 1571], [1516, 1529, 1546, 1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1520, 1528, 1544, 1558, 1577, 1597], [], []]
private lemma chunk19_len : chunk19.length = 25 := rfl
private lemma chunk19_ok : checkChunk 1476 chunk19 = true := by decide
private def chunk20 : List (List ℕ) :=
  [[1508, 1522, 1532, 1543], [1510, 1517, 1531], [], [1514, 1525, 1538, 1555, 1571], [1516, 1529, 1546, 1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1520, 1528, 1544, 1558, 1577, 1597], [1522, 1532, 1543], [], [1517, 1531], [], [], [1523], [1525, 1538, 1555, 1571], [], [1529, 1546, 1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1531], [], [1535, 1549], [1528, 1544, 1558, 1577, 1597], [], [1532, 1543], [], [], [1538, 1555, 1571]]
private lemma chunk20_len : chunk20.length = 25 := rfl
private lemma chunk20_ok : checkChunk 1501 chunk20 = true := by decide
private def chunk21 : List (List ℕ) :=
  [[1540, 1550, 1561, 1574, 1591, 1607], [], [1544, 1558, 1577, 1597], [1546, 1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [], [1543], [], [1547, 1564, 1580, 1594, 1613], [1549], [], [1553], [1555, 1571], [], [1550, 1561, 1574, 1591, 1607], [1552, 1565, 1582, 1598, 1621], [], [], [1558, 1577, 1597], [], [1562, 1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1564, 1580, 1594, 1613], [], [], [1561, 1574, 1591, 1607]]
private lemma chunk21_len : chunk21.length = 25 := rfl
private lemma chunk21_ok : checkChunk 1526 chunk21 = true := by decide
private def chunk22 : List (List ℕ) :=
  [[], [1565, 1582, 1598, 1621], [], [], [1571], [1573, 1589, 1612, 1622, 1633, 1646, 1663], [], [1577, 1597], [], [], [1574, 1591, 1607], [1576, 1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1580, 1594, 1613], [1582, 1598, 1621], [], [], [1588, 1610, 1618, 1634, 1648, 1667], [], [1583], [], [], [1589, 1612, 1622, 1633, 1646, 1663], [1591, 1607], []]
private lemma chunk22_len : chunk22.length = 25 := rfl
private lemma chunk22_ok : checkChunk 1551 chunk22 = true := by decide
private def chunk23 : List (List ℕ) :=
  [[1595, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1597], [], [], [1594, 1613], [], [1598, 1621], [], [], [1604, 1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1606, 1619], [], [1610, 1618, 1634, 1648, 1667], [1612, 1622, 1633, 1646, 1663], [], [1607], [1609], [], [1613], [1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [], [1621], [], [1607]]
private lemma chunk23_len : chunk23.length = 25 := rfl
private lemma chunk23_ok : checkChunk 1576 chunk23 = true := by decide
private def chunk24 : List (List ℕ) :=
  [[], [], [1613], [1615, 1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1619], [], [], [], [1618, 1634, 1648, 1667], [], [1622, 1633, 1646, 1663], [], [], [1628, 1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1630, 1640, 1651, 1664, 1681, 1697], [], [1634, 1648, 1667], [], [], [], [1633, 1646, 1663], [], [1637], [1639, 1658, 1678, 1700, 1708, 1724, 1738, 1757, 1777]]
private lemma chunk24_len : chunk24.length = 25 := rfl
private lemma chunk24_ok : checkChunk 1601 chunk24 = true := by decide
private def chunk25 : List (List ℕ) :=
  [[], [], [1645, 1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1640, 1651, 1664, 1681, 1697], [1642, 1655, 1672, 1688, 1711, 1721], [], [1646, 1663], [1648, 1667], [], [1652, 1666, 1685, 1705, 1718, 1735, 1751, 1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [], [1658, 1678, 1700, 1708, 1724, 1738, 1757, 1777], [1651, 1664, 1681, 1697], [], [1655, 1672, 1688, 1711, 1721], [1657], [], [1661, 1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1663], [], [1667], [1669], []]
private lemma chunk25_len : chunk25.length = 25 := rfl
private lemma chunk25_ok : checkChunk 1626 chunk25 = true := by decide
private def chunk26 : List (List ℕ) :=
  [[1664, 1681, 1697], [1666, 1685, 1705, 1718, 1735, 1751, 1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [1670, 1684, 1703, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1672, 1688, 1711, 1721], [], [], [1678, 1700, 1708, 1724, 1738, 1757, 1777], [], [1673, 1690, 1706, 1720, 1730, 1741], [1675, 1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [], [1681, 1697], [], [1685, 1705, 1718, 1735, 1751, 1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [], [], [1684, 1703, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1688, 1711, 1721], [1690, 1706, 1720, 1730, 1741], [], [1694, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901]]
private lemma chunk26_len : chunk26.length = 25 := rfl
private lemma chunk26_ok : checkChunk 1651 chunk26 = true := by decide
private def chunk27 : List (List ℕ) :=
  [[1696, 1718, 1735, 1751, 1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [1700, 1708, 1724, 1738, 1757, 1777], [1702, 1712, 1723], [], [1697], [1699], [], [1703, 1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1705, 1718, 1735, 1751, 1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [1709], [1711, 1721], [], [1706, 1720, 1730, 1741], [1708, 1724, 1738, 1757, 1777], [], [], [1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1718, 1735, 1751, 1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [], [], [1708, 1724, 1738, 1757, 1777]]
private lemma chunk27_len : chunk27.length = 25 := rfl
private lemma chunk27_ok : checkChunk 1676 chunk27 = true := by decide
private def chunk28 : List (List ℕ) :=
  [[], [1712, 1723], [1714, 1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1718, 1735, 1751, 1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [1720, 1730, 1741], [], [1724, 1738, 1757, 1777], [], [], [1721], [1723], [], [1727, 1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1729, 1748, 1768, 1790, 1807, 1823], [], [1733], [1735, 1751, 1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [1730, 1741], [], [], [], [1738, 1757, 1777], []]
private lemma chunk28_len : chunk28.length = 25 := rfl
private lemma chunk28_ok : checkChunk 1701 chunk28 = true := by decide
private def chunk29 : List (List ℕ) :=
  [[1742, 1756, 1775, 1795, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [1744, 1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1748, 1768, 1790, 1807, 1823], [1741], [], [1745, 1762, 1778, 1801], [], [], [1751, 1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [1753], [], [1757, 1777], [1759], [], [], [1756, 1775, 1795, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [1760, 1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [1762, 1778, 1801], [], [], [1768, 1790, 1807, 1823], [], [1763, 1780, 1796, 1819, 1838, 1858, 1880, 1897, 1922, 1936, 1955, 1975, 1997]]
private lemma chunk29_len : chunk29.length = 25 := rfl
private lemma chunk29_ok : checkChunk 1726 chunk29 = true := by decide
private def chunk30 : List (List ℕ) :=
  [[1765, 1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [], [1771, 1787], [], [1775, 1795, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [1777], [], [], [1774, 1793, 1813, 1826, 1843, 1859, 1882, 1901], [], [1778, 1801], [1780, 1796, 1819, 1838, 1858, 1880, 1897, 1922, 1936, 1955, 1975, 1997], [], [1784, 1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [1786, 1808, 1825, 1841, 1855, 1874, 1894, 1916, 1933], [], [1790, 1807, 1823], [1792, 1811], [], [1787], [1789], [], [1793, 1813, 1826, 1843, 1859, 1882, 1901], [1795, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933]]
private lemma chunk30_len : chunk30.length = 25 := rfl
private lemma chunk30_ok : checkChunk 1751 chunk30 = true := by decide
private def chunk31 : List (List ℕ) :=
  [[], [], [1801], [], [1796, 1819, 1838, 1858, 1880, 1897, 1922, 1936, 1955, 1975, 1997], [1798, 1823], [], [], [1804, 1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [1808, 1825, 1841, 1855, 1874, 1894, 1916, 1933], [], [], [], [1807, 1823], [], [1811], [1813, 1826, 1843, 1859, 1882, 1901], [], [1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [1819, 1838, 1858, 1880, 1897, 1922, 1936, 1955, 1975, 1997], [], [1823], [1825, 1841, 1855, 1874, 1894, 1916, 1933], []]
private lemma chunk31_len : chunk31.length = 25 := rfl
private lemma chunk31_ok : checkChunk 1776 chunk31 = true := by decide
private def chunk32 : List (List ℕ) :=
  [[], [1813, 1826, 1843, 1859, 1882, 1901], [], [1817, 1834, 1850, 1864, 1883, 1903, 1916, 1933], [1819, 1838, 1858, 1880, 1897, 1922, 1936, 1955, 1975, 1997], [], [1823], [1825, 1841, 1855, 1874, 1894, 1916, 1933], [], [1820, 1831], [], [], [1826, 1843, 1859, 1882, 1901], [1828, 1847], [], [1832, 1846, 1865, 1885, 1907], [1834, 1850, 1864, 1883, 1903, 1916, 1933], [], [1838, 1858, 1880, 1897, 1922, 1936, 1955, 1975, 1997], [1831], [], [1835, 1852, 1868, 1891, 1910, 1921, 1934, 1951], [], [], [1841, 1855, 1874, 1894, 1916, 1933]]
private lemma chunk32_len : chunk32.length = 25 := rfl
private lemma chunk32_ok : checkChunk 1801 chunk32 = true := by decide
private def chunk33 : List (List ℕ) :=
  [[1843, 1859, 1882, 1901], [], [1847], [1849, 1871], [], [], [1846, 1865, 1885, 1907], [], [1850, 1864, 1883, 1903, 1916, 1933], [1852, 1868, 1891, 1910, 1921, 1934, 1951], [], [1856, 1876, 1898, 1924, 1940, 1954, 1973], [1858, 1880, 1897, 1922, 1936, 1955, 1975, 1997], [], [1853, 1870, 1886, 1909, 1928, 1948, 1970, 1987], [1855, 1874, 1894, 1916, 1933], [], [1859, 1882, 1901], [1861], [], [1865, 1885, 1907], [], [], [1871], [1864, 1883, 1903, 1916, 1933]]
private lemma chunk33_len : chunk33.length = 25 := rfl
private lemma chunk33_ok : checkChunk 1826 chunk33 = true := by decide
private def chunk34 : List (List ℕ) :=
  [[], [1868, 1891, 1910, 1921, 1934, 1951], [1870, 1886, 1909, 1928, 1948, 1970, 1987], [], [1874, 1894, 1916, 1933], [1876, 1898, 1924, 1940, 1954, 1973], [], [1880, 1897, 1922, 1936, 1955, 1975, 1997], [1882, 1901], [], [], [1879], [], [1883, 1903, 1916, 1933], [1885, 1907], [], [], [1891, 1910, 1921, 1934, 1951], [], [1886, 1909, 1928, 1948, 1970, 1987], [], [], [], [1894, 1916, 1933], []]
private lemma chunk34_len : chunk34.length = 25 := rfl
private lemma chunk34_ok : checkChunk 1851 chunk34 = true := by decide
private def chunk35 : List (List ℕ) :=
  [[1898, 1924, 1940, 1954, 1973], [], [], [], [1897, 1922, 1936, 1955, 1975, 1997], [], [1901], [1903, 1916, 1933], [], [1907], [1909, 1928, 1948, 1970, 1987], [], [1913], [], [], [1910, 1921, 1934, 1951], [1912, 1925, 1942, 1958, 1981, 2000, 2002, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [], [1916, 1933], [1918, 1937, 1957, 1979], [], [1922, 1936, 1955, 1975, 1997], [1924, 1940, 1954, 1973], [], [1910, 1921, 1934, 1951]]
private lemma chunk35_len : chunk35.length = 25 := rfl
private lemma chunk35_ok : checkChunk 1876 chunk35 = true := by decide
private def chunk36 : List (List ℕ) :=
  [[], [], [1916, 1933], [1918, 1937, 1957, 1979], [], [1922, 1936, 1955, 1975, 1997], [], [], [1928, 1948, 1970, 1987], [1921, 1934, 1951], [], [1925, 1942, 1958, 1981, 2000, 2002, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [], [], [1931], [1933], [], [1937, 1957, 1979], [1939, 1961, 1978, 2003], [], [1934, 1951], [1936, 1955, 1975, 1997], [], [1940, 1954, 1973], [1942, 1958, 1981, 2000, 2002, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141]]
private lemma chunk36_len : chunk36.length = 25 := rfl
private lemma chunk36_ok : checkChunk 1901 chunk36 = true := by decide
private def chunk37 : List (List ℕ) :=
  [[], [1946, 1966, 1988, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [1948, 1970, 1987], [], [1943, 1960, 1976, 1999], [], [], [], [1951], [], [1955, 1975, 1997], [1957, 1979], [], [1961, 1978, 2003], [1954, 1973], [], [1958, 1981, 2000, 2002, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [1960, 1976, 1999], [], [1964, 1984, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [1966, 1988, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [], [1970, 1987], [], []]
private lemma chunk37_len : chunk37.length = 25 := rfl
private lemma chunk37_ok : checkChunk 1926 chunk37 = true := by decide
private def chunk38 : List (List ℕ) :=
  [[], [1969, 1994, 2017], [], [1973], [1975, 1997], [], [1979], [1981, 2000, 2002, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [], [1976, 1999], [1978, 2003], [], [1982, 2002, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [1984, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [], [1988, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [1990, 2009, 2020, 2024, 2032, 2039], [], [1994, 2017], [1987], [], [1991, 2011], [], [], [1997]]
private lemma chunk38_len : chunk38.length = 25 := rfl
private lemma chunk38_ok : checkChunk 1951 chunk38 = true := by decide
private def chunk39 : List (List ℕ) :=
  [[1999], [], [2003], [], [], [2000, 2002, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [2002, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [], [2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [2008, 2018, 2029], [], [], [2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [], [2009, 2020, 2024, 2032, 2039], [2011], [], [], [2017], [], [2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141], [], [], [], [2002, 2006, 2014, 2021, 2026, 2036, 2047, 2060, 2068, 2084, 2098, 2117, 2128, 2141]]
private lemma chunk39_len : chunk39.length = 25 := rfl
private lemma chunk39_ok : checkChunk 1976 chunk39 = true := by decide

theorem solve : OMA.R_oeis_a113604_R1_H2_R1_H3_R1.H1 := by
  intro n hlo hhi hall
  have h3 : ¬ 3 ∣ n := by simpa using (hall 0).1
  have h3m : n % 3 ≠ 0 := fun h => h3 ⟨n / 3, by omega⟩
  if h0 : 1001 ≤ n ∧ n < 1026 then
    exact checkChunk_sound _ 1001 chunk0_ok n h0.1 (by rw [chunk0_len]; exact h0.2) h3m
  else
  if h1 : 1026 ≤ n ∧ n < 1051 then
    exact checkChunk_sound _ 1026 chunk1_ok n h1.1 (by rw [chunk1_len]; exact h1.2) h3m
  else
  if h2 : 1051 ≤ n ∧ n < 1076 then
    exact checkChunk_sound _ 1051 chunk2_ok n h2.1 (by rw [chunk2_len]; exact h2.2) h3m
  else
  if h3 : 1076 ≤ n ∧ n < 1101 then
    exact checkChunk_sound _ 1076 chunk3_ok n h3.1 (by rw [chunk3_len]; exact h3.2) h3m
  else
  if h4 : 1101 ≤ n ∧ n < 1126 then
    exact checkChunk_sound _ 1101 chunk4_ok n h4.1 (by rw [chunk4_len]; exact h4.2) h3m
  else
  if h5 : 1126 ≤ n ∧ n < 1151 then
    exact checkChunk_sound _ 1126 chunk5_ok n h5.1 (by rw [chunk5_len]; exact h5.2) h3m
  else
  if h6 : 1151 ≤ n ∧ n < 1176 then
    exact checkChunk_sound _ 1151 chunk6_ok n h6.1 (by rw [chunk6_len]; exact h6.2) h3m
  else
  if h7 : 1176 ≤ n ∧ n < 1201 then
    exact checkChunk_sound _ 1176 chunk7_ok n h7.1 (by rw [chunk7_len]; exact h7.2) h3m
  else
  if h8 : 1201 ≤ n ∧ n < 1226 then
    exact checkChunk_sound _ 1201 chunk8_ok n h8.1 (by rw [chunk8_len]; exact h8.2) h3m
  else
  if h9 : 1226 ≤ n ∧ n < 1251 then
    exact checkChunk_sound _ 1226 chunk9_ok n h9.1 (by rw [chunk9_len]; exact h9.2) h3m
  else
  if h10 : 1251 ≤ n ∧ n < 1276 then
    exact checkChunk_sound _ 1251 chunk10_ok n h10.1 (by rw [chunk10_len]; exact h10.2) h3m
  else
  if h11 : 1276 ≤ n ∧ n < 1301 then
    exact checkChunk_sound _ 1276 chunk11_ok n h11.1 (by rw [chunk11_len]; exact h11.2) h3m
  else
  if h12 : 1301 ≤ n ∧ n < 1326 then
    exact checkChunk_sound _ 1301 chunk12_ok n h12.1 (by rw [chunk12_len]; exact h12.2) h3m
  else
  if h13 : 1326 ≤ n ∧ n < 1351 then
    exact checkChunk_sound _ 1326 chunk13_ok n h13.1 (by rw [chunk13_len]; exact h13.2) h3m
  else
  if h14 : 1351 ≤ n ∧ n < 1376 then
    exact checkChunk_sound _ 1351 chunk14_ok n h14.1 (by rw [chunk14_len]; exact h14.2) h3m
  else
  if h15 : 1376 ≤ n ∧ n < 1401 then
    exact checkChunk_sound _ 1376 chunk15_ok n h15.1 (by rw [chunk15_len]; exact h15.2) h3m
  else
  if h16 : 1401 ≤ n ∧ n < 1426 then
    exact checkChunk_sound _ 1401 chunk16_ok n h16.1 (by rw [chunk16_len]; exact h16.2) h3m
  else
  if h17 : 1426 ≤ n ∧ n < 1451 then
    exact checkChunk_sound _ 1426 chunk17_ok n h17.1 (by rw [chunk17_len]; exact h17.2) h3m
  else
  if h18 : 1451 ≤ n ∧ n < 1476 then
    exact checkChunk_sound _ 1451 chunk18_ok n h18.1 (by rw [chunk18_len]; exact h18.2) h3m
  else
  if h19 : 1476 ≤ n ∧ n < 1501 then
    exact checkChunk_sound _ 1476 chunk19_ok n h19.1 (by rw [chunk19_len]; exact h19.2) h3m
  else
  if h20 : 1501 ≤ n ∧ n < 1526 then
    exact checkChunk_sound _ 1501 chunk20_ok n h20.1 (by rw [chunk20_len]; exact h20.2) h3m
  else
  if h21 : 1526 ≤ n ∧ n < 1551 then
    exact checkChunk_sound _ 1526 chunk21_ok n h21.1 (by rw [chunk21_len]; exact h21.2) h3m
  else
  if h22 : 1551 ≤ n ∧ n < 1576 then
    exact checkChunk_sound _ 1551 chunk22_ok n h22.1 (by rw [chunk22_len]; exact h22.2) h3m
  else
  if h23 : 1576 ≤ n ∧ n < 1601 then
    exact checkChunk_sound _ 1576 chunk23_ok n h23.1 (by rw [chunk23_len]; exact h23.2) h3m
  else
  if h24 : 1601 ≤ n ∧ n < 1626 then
    exact checkChunk_sound _ 1601 chunk24_ok n h24.1 (by rw [chunk24_len]; exact h24.2) h3m
  else
  if h25 : 1626 ≤ n ∧ n < 1651 then
    exact checkChunk_sound _ 1626 chunk25_ok n h25.1 (by rw [chunk25_len]; exact h25.2) h3m
  else
  if h26 : 1651 ≤ n ∧ n < 1676 then
    exact checkChunk_sound _ 1651 chunk26_ok n h26.1 (by rw [chunk26_len]; exact h26.2) h3m
  else
  if h27 : 1676 ≤ n ∧ n < 1701 then
    exact checkChunk_sound _ 1676 chunk27_ok n h27.1 (by rw [chunk27_len]; exact h27.2) h3m
  else
  if h28 : 1701 ≤ n ∧ n < 1726 then
    exact checkChunk_sound _ 1701 chunk28_ok n h28.1 (by rw [chunk28_len]; exact h28.2) h3m
  else
  if h29 : 1726 ≤ n ∧ n < 1751 then
    exact checkChunk_sound _ 1726 chunk29_ok n h29.1 (by rw [chunk29_len]; exact h29.2) h3m
  else
  if h30 : 1751 ≤ n ∧ n < 1776 then
    exact checkChunk_sound _ 1751 chunk30_ok n h30.1 (by rw [chunk30_len]; exact h30.2) h3m
  else
  if h31 : 1776 ≤ n ∧ n < 1801 then
    exact checkChunk_sound _ 1776 chunk31_ok n h31.1 (by rw [chunk31_len]; exact h31.2) h3m
  else
  if h32 : 1801 ≤ n ∧ n < 1826 then
    exact checkChunk_sound _ 1801 chunk32_ok n h32.1 (by rw [chunk32_len]; exact h32.2) h3m
  else
  if h33 : 1826 ≤ n ∧ n < 1851 then
    exact checkChunk_sound _ 1826 chunk33_ok n h33.1 (by rw [chunk33_len]; exact h33.2) h3m
  else
  if h34 : 1851 ≤ n ∧ n < 1876 then
    exact checkChunk_sound _ 1851 chunk34_ok n h34.1 (by rw [chunk34_len]; exact h34.2) h3m
  else
  if h35 : 1876 ≤ n ∧ n < 1901 then
    exact checkChunk_sound _ 1876 chunk35_ok n h35.1 (by rw [chunk35_len]; exact h35.2) h3m
  else
  if h36 : 1901 ≤ n ∧ n < 1926 then
    exact checkChunk_sound _ 1901 chunk36_ok n h36.1 (by rw [chunk36_len]; exact h36.2) h3m
  else
  if h37 : 1926 ≤ n ∧ n < 1951 then
    exact checkChunk_sound _ 1926 chunk37_ok n h37.1 (by rw [chunk37_len]; exact h37.2) h3m
  else
  if h38 : 1951 ≤ n ∧ n < 1976 then
    exact checkChunk_sound _ 1951 chunk38_ok n h38.1 (by rw [chunk38_len]; exact h38.2) h3m
  else
  if h39 : 1976 ≤ n ∧ n < 2001 then
    exact checkChunk_sound _ 1976 chunk39_ok n h39.1 (by rw [chunk39_len]; exact h39.2) h3m
  else
  omega

end OMA.P_oeis_a113604_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a113604_R1_H2_R1_H3_R1.H1 :=
  OMA.P_oeis_a113604_R1_H2_R1_H3_R1_H1.solve
