import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate89H8Group31
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 34, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61, 68, 72, 73, 76, 80, 81, 84, 88, 89, 92, 136, 140, 144, 145, 148, 149, 152, 156, 204, 208, 209, 212, 216, 220, 272, 276, 280, 284, 340, 344, 348, 408, 412, 476]

def vectors : DenseMomentVectors := [
    (239220753000372, #[-16040, 2934, -10577, 44624, -14996, 5600, -14996, 5600, -16918, 3510, -14996, 5600, -16918, 3510, -16918, 3510, 27520, -12233, 4895, -7403, -5419, -7403, -5419, 27735, -8579, -7403, -5419, 27735, -8579, 27735, -8579, -10709, -13784, 17215, -2070, 12073, 256, -2070, 12073, 256, 8168, -9613, 3313, 17215, 256, -2070, 12073, 8168, -9613, 256, 3313, -193, 8168, -9613, 3376, 3376, -1393, 17215, 256, 256, 3313, -193, 3376, -1393, -193, -1393, -7730]),
    (179755541704816, #[13189, 10330, 54850, -6493, -20590, 2339, -20590, 2339, -11056, 5921, -20590, 2339, -11056, 5921, -11056, 5921, -24941, -6200, -20939, 17951, -18831, 17951, -18831, -12337, -4793, 17951, -18831, -12337, -4793, -12337, -4793, -48, 13302, 1170, -2292, 9856, -849, -2292, 9856, -849, 2335, -598, 884, 1170, -849, -2292, 9856, 2335, -598, -849, 884, 13600, 2335, -598, -4634, -4634, 4845, 1170, -849, -849, 884, 13600, -4634, 4845, 13600, 4845, -7175]),
    (170771905438596, #[9068, 9030, -10752, -42457, 23263, 5184, 23263, 5184, 1959, -8012, 23263, 5184, 1959, -8012, 1959, -8012, 4711, 26042, -9986, 18233, -32, 18233, -32, -10968, 6153, 18233, -32, -10968, 6153, -10968, 6153, 25872, -3421, -9535, -16045, -5576, -5000, -16045, -5576, -5000, -2012, 2374, -21843, -9535, -5000, -16045, -5576, -2012, 2374, -5000, -21843, -113, -2012, 2374, 377, 377, 8616, -9535, -5000, -5000, -21843, -113, 377, 8616, -113, 8616, -9216]),
    (172020066600580, #[25316, -2667, -7689, -9900, 9427, -16359, 9427, -16359, 7822, -15671, 9427, -16359, 7822, -15671, 7822, -15671, -32372, 5613, -10113, -10555, -3674, -10555, -3674, 1182, 16273, -10555, -3674, 1182, 16273, 1182, 16273, 999, -18782, 11964, 338, 82, -4680, 338, 82, -4680, -5890, 27724, 15732, 11964, -4680, 338, 82, -5890, 27724, -4680, 15732, 4986, -5890, 27724, -3957, -3957, -14841, 11964, -4680, -4680, 15732, 4986, -3957, -14841, 4986, -14841, -353]),
    (68295785144400, #[0, 0, 0, 0, 4335, 11599, -3184, -8519, 1862, -2463, -1151, -3080, 5149, -6811, -7010, 9274, 0, 0, 0, 9269, 1933, -6808, -1420, 5406, -778, -2461, -513, 14951, -2152, -20357, 2931, 0, 0, 5540, 4322, 3489, -26677, 11953, 9650, -19484, -9329, -8402, -32053, -4069, 26659, -16275, -13139, 6852, 6171, 7244, 23541, -5733, 2477, 2231, -36483, 26795, -6179, -1471, 19433, -7175, 8512, -15856, 9688, -17091, 21589, 23271, 0]),
    (79392255830184, #[17838, -1469, 6778, -8734, 5199, -6972, 5199, -6972, -1546, -9611, 5199, -6972, -1546, -9611, -1546, -9611, -24285, -5812, -35715, 7255, 3661, 7255, 3661, 6688, 24823, 7255, 3661, 6688, 24823, 6688, 24823, 21347, 20397, 23945, -17571, -6459, 869, -17571, -6459, 869, -7423, -8786, -7732, 23945, 869, -17571, -6459, -7423, -8786, 869, -7732, -600, -7423, -8786, -15059, -15059, 3164, 23945, 869, 869, -7732, -600, -15059, 3164, -600, 3164, 5551]),
    (637437957348940, #[-22910, -31084, -1855, 11765, -2159, 3299, -2159, 3299, 12498, 15510, -2159, 3299, 12498, 15510, 12498, 15510, 22561, -522, 9615, -8040, 705, -8040, 705, -10632, -530, -8040, 705, -10632, -530, -10632, -530, 9178, -7168, -3197, 7932, -6245, 12851, 7932, -6245, 12851, -9108, -3226, -2201, -3197, 12851, 7932, -6245, -9108, -3226, 12851, -2201, 20910, -9108, -3226, -30818, -30818, -4921, -3197, 12851, 12851, -2201, 20910, -30818, -4921, 20910, -4921, 1381]),
    (599810944938304, #[0, 0, 0, 0, -72, 188, 5342, -13978, -2937, 8329, -5270, 13791, 2977, -8442, -40, 113, 0, 0, 0, 81, 201, -6035, -14953, -10748, 3691, 5954, 14752, 10894, -3742, -146, 50, 0, 0, 140, -971, -11754, 370, 985, 11914, -822, -479, -236, 155, -10436, 17120, -13, -160, 35689, 17596, 16536, -11536, 35114, -35210, -17360, -191, 14257, -18853, 10296, -16906, -16298, 11381, -35592, -14066, 19109, 478, -257, 0]),
    (268628332083716, #[-15589, 11532, -6045, 10391, -5681, 3610, -5681, 3610, 17392, 7826, -5681, 3610, 17392, 7826, 17392, 7826, 15463, -29668, 11855, -8895, 14787, -8895, 14787, -10175, -12712, -8895, 14787, -10175, -12712, -10175, -12712, -11097, 13212, -2918, -6766, 6357, 17118, -6766, 6357, 17118, -7275, -17801, 15071, -2918, 17118, -6766, 6357, -7275, -17801, 17118, 15071, -12487, -7275, -17801, -10813, -10813, 3078, -2918, 17118, 17118, 15071, -12487, -10813, 3078, -12487, 3078, 18054]),
    (167657233131388, #[9964, 24957, -9113, -6598, -7517, -17925, -7517, -17925, 24074, 13843, -7517, -17925, 24074, 13843, 24074, 13843, 1532, -15351, -9458, 5937, 20338, 5937, 20338, 654, -3768, 5937, 20338, 654, -3768, 654, -3768, 6766, 9341, 2826, 3892, 14090, -8686, 3892, 14090, -8686, -11069, -25996, 4842, 2826, -8686, 3892, 14090, -11069, -25996, -8686, 4842, -2672, -11069, -25996, 1975, 1975, -4743, 2826, -8686, -8686, 4842, -2672, 1975, -4743, -2672, -4743, 13033]),
    (653605082755284, #[0, 0, 0, 0, -406, 4254, 630, -6606, 1035, 1771, -224, 2352, -2906, -4974, 1871, 3203, 0, 0, 0, 14288, 3692, -22189, -5733, -6689, -6931, 7901, 2042, 18785, 19466, -12096, -12534, 0, 0, 12232, 8413, 6728, -4997, -23627, -18896, -11719, -7361, 1092, -28273, -18997, 12267, 15214, 12167, 11431, -1696, 13694, 43907, -3475, -4070, 604, -20506, 31845, 6493, 6764, -8696, -548, -15635, 9759, -11340, -18234, -6284, 11741, 0]),
    (294942312670940, #[-6189, 26776, -244, 8156, -5866, 11395, -5866, 11395, -4234, 6836, -5866, 11395, -4234, 6836, -4234, 6836, -4099, -27489, 2983, -1240, 3183, -1240, 3183, -15921, -6121, -1240, 3183, -15921, -6121, -15921, -6121, -2873, 7403, -9709, 11466, -23872, 13141, 11466, -23872, 13141, -15848, 8086, 17273, -9709, 13141, 11466, -23872, -15848, 8086, 13141, 17273, 16831, -15848, 8086, 8931, 8931, -9881, -9709, 13141, 13141, 17273, 16831, 8931, -9881, 16831, -9881, -9468]),
    (46741528135192, #[-25008, 39706, -9308, 20396, -6418, 3412, -6418, 3412, 8220, 12774, -6418, 3412, 8220, 12774, 8220, 12774, 12929, -9010, 9425, -5818, 10464, -5818, 10464, -16821, -10635, -5818, 10464, -16821, -10635, -16821, -10635, -19957, -12517, -304, 7393, -11153, 13033, 7393, -11153, 13033, -16978, -9488, 15906, -304, 13033, 7393, -11153, -16978, -9488, 13033, 15906, 10749, -16978, -9488, 6105, 6105, 2904, -304, 13033, 13033, 15906, 10749, 6105, 2904, 10749, 2904, 594]),
    (14913788220584, #[-17181, 30331, -8011, 12127, -5923, 5887, -5923, 5887, 9386, 10108, -5923, 5887, 9386, 10108, 9386, 10108, 8617, -32625, -7324, -1010, 18068, -1010, 18068, -11395, -7007, -1010, 18068, -11395, -7007, -11395, -7007, 1818, 23388, 4027, 3539, -16962, 10961, 3539, -16962, 10961, -18488, -14781, 12308, 4027, 10961, 3539, -16962, -18488, -14781, 10961, 12308, -4974, -18488, -14781, 14242, 14242, -2077, 4027, 10961, 10961, 12308, -4974, 14242, -2077, -4974, -2077, 5522])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 67, 67, 6, 7, 67, 67, 8, 9, 67, 67, 10, 11, 67, 67, 12, 13, 67, 67, 14, 15, 67, 67, 16, 17, 67, 67, 67, 67, 18, 67, 19, 20, 67, 67, 21, 22, 67, 67, 23, 24, 67, 67, 25, 26, 67, 67, 27, 28, 67, 67, 29, 30, 67, 67, 31, 32, 67, 67, 67, 67, 67, 67, 33, 67, 67, 67, 34, 35, 67, 67, 36, 67, 67, 67, 37, 38, 67, 67, 39, 67, 67, 67, 40, 41, 67, 67, 42, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 43, 67, 67, 67, 44, 67, 67, 67, 45, 46, 67, 67, 47, 48, 67, 67, 49, 67, 67, 67, 50, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 51, 67, 67, 67, 52, 53, 67, 67, 54, 67, 67, 67, 55, 67, 67, 67, 56, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 57, 67, 67, 67, 58, 67, 67, 67, 59, 67, 67, 67, 60, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 61, 67, 67, 67, 62, 67, 67, 67, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 64, 67, 67, 67, 65, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 66, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 512 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankSourceWindow24 : checkIndexWindow (checkRankSource 512 codes ranks) 24 24 = true := by
  decide +kernel

private theorem rankSourceWindow48 : checkIndexWindow (checkRankSource 512 codes ranks) 48 19 = true := by
  decide +kernel

private theorem rankTargetWindow0 : checkIndexWindow (checkRankTarget 512 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankTargetWindow24 : checkIndexWindow (checkRankTarget 512 codes ranks) 24 24 = true := by
  decide +kernel

private theorem rankTargetWindow48 : checkIndexWindow (checkRankTarget 512 codes ranks) 48 24 = true := by
  decide +kernel

private theorem rankTargetWindow72 : checkIndexWindow (checkRankTarget 512 codes ranks) 72 24 = true := by
  decide +kernel

private theorem rankTargetWindow96 : checkIndexWindow (checkRankTarget 512 codes ranks) 96 24 = true := by
  decide +kernel

private theorem rankTargetWindow120 : checkIndexWindow (checkRankTarget 512 codes ranks) 120 24 = true := by
  decide +kernel

private theorem rankTargetWindow144 : checkIndexWindow (checkRankTarget 512 codes ranks) 144 24 = true := by
  decide +kernel

private theorem rankTargetWindow168 : checkIndexWindow (checkRankTarget 512 codes ranks) 168 24 = true := by
  decide +kernel

private theorem rankTargetWindow192 : checkIndexWindow (checkRankTarget 512 codes ranks) 192 24 = true := by
  decide +kernel

private theorem rankTargetWindow216 : checkIndexWindow (checkRankTarget 512 codes ranks) 216 24 = true := by
  decide +kernel

private theorem rankTargetWindow240 : checkIndexWindow (checkRankTarget 512 codes ranks) 240 24 = true := by
  decide +kernel

private theorem rankTargetWindow264 : checkIndexWindow (checkRankTarget 512 codes ranks) 264 24 = true := by
  decide +kernel

private theorem rankTargetWindow288 : checkIndexWindow (checkRankTarget 512 codes ranks) 288 24 = true := by
  decide +kernel

private theorem rankTargetWindow312 : checkIndexWindow (checkRankTarget 512 codes ranks) 312 24 = true := by
  decide +kernel

private theorem rankTargetWindow336 : checkIndexWindow (checkRankTarget 512 codes ranks) 336 24 = true := by
  decide +kernel

private theorem rankTargetWindow360 : checkIndexWindow (checkRankTarget 512 codes ranks) 360 24 = true := by
  decide +kernel

private theorem rankTargetWindow384 : checkIndexWindow (checkRankTarget 512 codes ranks) 384 24 = true := by
  decide +kernel

private theorem rankTargetWindow408 : checkIndexWindow (checkRankTarget 512 codes ranks) 408 24 = true := by
  decide +kernel

private theorem rankTargetWindow432 : checkIndexWindow (checkRankTarget 512 codes ranks) 432 24 = true := by
  decide +kernel

private theorem rankTargetWindow456 : checkIndexWindow (checkRankTarget 512 codes ranks) 456 24 = true := by
  decide +kernel

private theorem rankTargetWindow480 : checkIndexWindow (checkRankTarget 512 codes ranks) 480 24 = true := by
  decide +kernel

private theorem rankTargetWindow504 : checkIndexWindow (checkRankTarget 512 codes ranks) 504 8 = true := by
  decide +kernel

private theorem ranksChecked : checkCodeRanks 512 codes ranks = true := by
  apply checkCodeRanks_of_parts
  · intro i hi
    change i < 67 at hi
    by_cases hSource0 : i < 24
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 24 rankSourceWindow0 (by omega) (by omega)
    by_cases hSource24 : i < 48
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 24 24 rankSourceWindow24 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 48 19 rankSourceWindow48 (by omega) (by omega)
  · intro i hi
    change i < 512 at hi
    by_cases hTarget0 : i < 24
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 0 24 rankTargetWindow0 (by omega) (by omega)
    by_cases hTarget24 : i < 48
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 24 24 rankTargetWindow24 (by omega) (by omega)
    by_cases hTarget48 : i < 72
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 48 24 rankTargetWindow48 (by omega) (by omega)
    by_cases hTarget72 : i < 96
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 72 24 rankTargetWindow72 (by omega) (by omega)
    by_cases hTarget96 : i < 120
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 96 24 rankTargetWindow96 (by omega) (by omega)
    by_cases hTarget120 : i < 144
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 120 24 rankTargetWindow120 (by omega) (by omega)
    by_cases hTarget144 : i < 168
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 144 24 rankTargetWindow144 (by omega) (by omega)
    by_cases hTarget168 : i < 192
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 168 24 rankTargetWindow168 (by omega) (by omega)
    by_cases hTarget192 : i < 216
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 192 24 rankTargetWindow192 (by omega) (by omega)
    by_cases hTarget216 : i < 240
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 216 24 rankTargetWindow216 (by omega) (by omega)
    by_cases hTarget240 : i < 264
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 240 24 rankTargetWindow240 (by omega) (by omega)
    by_cases hTarget264 : i < 288
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 264 24 rankTargetWindow264 (by omega) (by omega)
    by_cases hTarget288 : i < 312
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 288 24 rankTargetWindow288 (by omega) (by omega)
    by_cases hTarget312 : i < 336
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 312 24 rankTargetWindow312 (by omega) (by omega)
    by_cases hTarget336 : i < 360
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 336 24 rankTargetWindow336 (by omega) (by omega)
    by_cases hTarget360 : i < 384
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 360 24 rankTargetWindow360 (by omega) (by omega)
    by_cases hTarget384 : i < 408
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 384 24 rankTargetWindow384 (by omega) (by omega)
    by_cases hTarget408 : i < 432
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 408 24 rankTargetWindow408 (by omega) (by omega)
    by_cases hTarget432 : i < 456
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 432 24 rankTargetWindow432 (by omega) (by omega)
    by_cases hTarget456 : i < 480
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 456 24 rankTargetWindow456 (by omega) (by omega)
    by_cases hTarget480 : i < 504
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 480 24 rankTargetWindow480 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 504 8 rankTargetWindow504 (by omega) (by omega)

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  have sizes : ∀ vector ∈ vectors, vector.2.size = codes.length := by decide +kernel
  exact (prepareVectors_momentRowsFromVectors codes vectors (checkCodeRanks_nodup _ _ _ ranksChecked) sizes).symm

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes :=
  momentRowsFromVectors_covers codes vectors

theorem ranksCorrect (i : Fin 512) : ranks[i.val]?.getD codes.length = codes.idxOf i.val :=
  checkCodeRanks_eq _ _ _ ranksChecked i

def group : EvaluatedRootGroup 25 8 89 89 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0xb
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate89H8Group31
