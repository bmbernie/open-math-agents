import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate89H8Group15
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 24, 25, 34, 36, 37, 38, 40, 41, 48, 49, 56, 57, 68, 70, 72, 73, 80, 81, 88, 89, 102, 104, 105, 112, 113, 120, 121, 136, 144, 145, 152, 272, 280, 408]

def vectors : DenseMomentVectors := [
    (344706754227561, #[0, 0, -25984, 49355, 25984, -49355, 0, 0, -3291, 6250, 3291, -6250, 0, 0, 40164, 0, 0, -5051, 7159, -5296, 5549, -4105, 6228, 2769, -40164, 5051, -5549, 4105, -7159, 5296, -6228, -2769, 0, 789, 351, -789, -351, 0, 0, 5086, 0, 0, -640, -5086, 640, 0]),
    (147914445800286, #[0, 0, 22430, 4769, 22430, 4769, -34320, 14563, -22430, -4769, -22430, -4769, 34320, -14563, 10163, -35614, -2505, -16496, 0, 0, 0, 0, -8118, -12683, 10163, -16496, 0, 0, 0, 0, -8118, -12683, 8906, 8118, 12683, 8118, 12683, 0, 0, -10163, 35614, 2505, 16496, -10163, 16496, -8906]),
    (173189847973956, #[0, 0, 10385, 8502, -10385, -8502, 0, 0, 41614, 34066, -41614, -34066, 0, 0, 3529, 0, 0, -6825, -9552, -9129, 5736, 5482, -5844, 2429, -3529, 6825, -5736, -5482, 9552, 9129, 5844, -2429, 0, -23417, 9735, 23417, -9735, 0, 0, 14142, 0, 0, -27347, -14142, 27347, 0]),
    (24426626703402, #[0, 0, 25641, 8069, 25641, 8069, 16501, -7679, -25641, -8069, -25641, -8069, -16501, 7679, -7029, 12955, -5320, 32618, 0, 0, 0, 0, -3013, 16965, -7029, 32618, 0, 0, 0, 0, -3013, 16965, -14385, 3013, -16965, 3013, -16965, 0, 0, 7029, -12955, 5320, -32618, 7029, -32618, 14385]),
    (248515482159879, #[0, 0, -39056, 23912, 39056, -23912, 0, 0, -35774, 21902, 35774, -21902, 0, 0, 3340, 0, 0, 6757, 12375, -5284, 543, -232, 20231, -7550, -3340, -6757, -543, 232, -12375, 5284, -20231, 7550, 0, 18531, -6916, -18531, 6916, 0, 0, 3059, 0, 0, 6189, -3059, -6189, 0]),
    (295474518829908, #[0, 0, -2046, -12420, -2046, -12420, -2477, -14073, 2046, 12420, 2046, 12420, 2477, 14073, 37100, -10362, -21367, 20006, 0, 0, 0, 0, 4896, -10549, 37100, 20006, 0, 0, 0, 0, 4896, -10549, 9551, -4896, 10549, -4896, 10549, 0, 0, -37100, 10362, 21367, -20006, -37100, -20006, -9551]),
    (270019850618496, #[0, 0, 2447, -9314, 2447, -9314, 14745, 7155, -2447, 9314, -2447, 9314, -14745, -7155, 28161, 10646, -39459, 18600, 0, 0, 0, 0, -7516, 6647, 28161, 18600, 0, 0, 0, 0, -7516, 6647, -19905, 7516, -6647, 7516, -6647, 0, 0, -28161, -10646, 39459, -18600, -28161, -18600, 19905]),
    (81299643698889, #[14593, 15958, 5897, 9238, 5897, 9238, -10091, -16143, 5897, 9238, 5897, 9238, -10091, -16143, 2493, 20017, -26327, -2911, 4243, -14836, 4243, -14836, -15793, 28790, 2493, -2911, 4243, -14836, 4243, -14836, -15793, 28790, 8799, -15793, 28790, -15793, 28790, 25692, -644, 2493, 20017, -26327, -2911, 2493, -2911, 8799]),
    (138348876575250, #[0, 0, 32234, 8442, -32234, -8442, 0, 0, -453, -119, 453, 119, 0, 0, -1424, 0, 0, 4441, -11422, 29635, -11748, 30480, -28895, -30930, 1424, -4441, 11748, -30480, 11422, -29635, 28895, 30930, 0, 407, 435, -407, -435, 0, 0, 20, 0, 0, -62, -20, 62, 0]),
    (22533033862350, #[0, 0, -20131, 14057, -20131, 14057, 7460, 5309, 20131, -14057, 20131, -14057, -7460, -5309, -11872, 10820, 20134, -24834, 0, 0, 0, 0, 7275, -27801, -11872, -24834, 0, 0, 0, 0, 7275, -27801, 4583, -7275, 27801, -7275, 27801, 0, 0, 11872, -10820, -20134, 24834, 11872, 24834, -4583]),
    (273167265897537, #[0, 0, -9615, 13987, 9615, -13987, 0, 0, -10512, 15291, 10512, -15291, 0, 0, 3130, 0, 0, -24207, 15631, 36080, -696, -1607, -6054, -25524, -3130, 24207, 696, 1607, -15631, -36080, 6054, 25524, 0, -6618, -27904, 6618, 27904, 0, 0, 3422, 0, 0, -26464, -3422, 26464, 0]),
    (48450840665469, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25517, -42999, -25517, 42999, 0, 0, 0, 0, -25517, 42999, 25517, -42999, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (823491541519449, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -47724, 14913, 47724, -14913, 0, 0, 0, 0, 47724, -14913, -47724, 14913, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (254494482838629, #[0, 0, 45542, -33462, -45542, 33462, 0, 0, -15029, 11042, 15029, -11042, 0, 0, -15769, 0, 0, 19754, 3864, -8410, 7671, -16695, -7056, 15647, 15769, -19754, -7671, 16695, -3864, 8410, 7056, -15647, 0, 2329, -5163, -2329, 5163, 0, 0, 5204, 0, 0, -6519, -5204, 6519, 0]),
    (314030910675603, #[0, 0, 4474, -11648, 4474, -11648, -2124, -17535, -4474, 11648, -4474, 11648, 2124, 17535, 35407, -4600, -35424, 11631, 0, 0, 0, 0, -12449, 895, 35407, 11631, 0, 0, 0, 0, -12449, 895, -3359, 12449, -895, 12449, -895, 0, 0, -35407, 4600, 35424, -11631, -35407, -11631, 3359]),
    (224044905468879, #[0, 0, -33458, 34754, 33458, -34754, 0, 0, -5154, 5353, 5154, -5353, 0, 0, 5969, 0, 0, -31808, -1933, -762, -1417, -558, 38252, 6303, -5969, 31808, 1417, 558, 1933, 762, -38252, -6303, 0, 5892, 971, -5892, -971, 0, 0, 919, 0, 0, -4899, -919, 4899, 0]),
    (53368386754155, #[0, 0, 1164, 148, -1164, -148, 0, 0, 14608, 1860, -14608, -1860, 0, 0, 441, 0, 0, 2170, -10072, -16298, 8586, 13893, -1645, 4307, -441, -2170, -8586, -13893, 10072, 16298, 1645, -4307, 0, -20650, 54064, 20650, -54064, 0, 0, 5541, 0, 0, 27236, -5541, -27236, 0]),
    (499779502266561, #[0, 0, -23360, 10444, -23360, 10444, -7810, 37385, 23360, -10444, 23360, -10444, 7810, -37385, -3433, -19450, 33652, -14348, 0, 0, 0, 0, 8334, -7443, -3433, -14348, 0, 0, 0, 0, 8334, -7443, -6007, -8334, 7443, -8334, 7443, 0, 0, 3433, 19450, -33652, 14348, 3433, 14348, 6007]),
    (39324286064184, #[14199, 38846, -9259, -12869, -9259, -12869, -3758, 1156, -9259, -12869, -9259, -12869, -3758, 1156, -8822, -9046, 31421, 16356, -2420, 8879, -2420, 8879, 848, -19778, -8822, 16356, -2420, 8879, -2420, 8879, 848, -19778, 6283, 848, -19778, 848, -19778, -35683, -21795, -8822, -9046, 31421, 16356, -8822, 16356, 6283]),
    (12169987259826, #[36203, -30335, -7616, -475, -7616, -475, 11581, -24615, -7616, -475, -7616, -475, 11581, -24615, -17873, -3233, 27353, 10770, 2171, 3760, 2171, 3760, -9496, 8609, -17873, 10770, 2171, 3760, 2171, 3760, -9496, 8609, -2803, -9496, 8609, -9496, 8609, -14643, -42829, -17873, -3233, 27353, 10770, -17873, 10770, -2803]),
    (27623745675042, #[0, 0, 10757, 13486, 10757, 13486, 34040, 6021, -10757, -13486, -10757, -13486, -34040, -6021, 6491, 8544, -3954, -5686, 0, 0, 0, 0, -16611, -11423, 6491, -5686, 0, 0, 0, 0, -16611, -11423, -46470, 16611, 11423, 16611, 11423, 0, 0, -6491, -8544, 3954, 5686, -6491, 5686, 46470])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 46, 46, 46, 46, 46, 46, 10, 11, 46, 46, 46, 46, 46, 46, 12, 13, 46, 46, 46, 46, 46, 46, 46, 46, 14, 46, 15, 16, 17, 46, 18, 19, 46, 46, 46, 46, 46, 46, 20, 21, 46, 46, 46, 46, 46, 46, 22, 23, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 24, 46, 25, 46, 26, 27, 46, 46, 46, 46, 46, 46, 28, 29, 46, 46, 46, 46, 46, 46, 30, 31, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 32, 46, 33, 34, 46, 46, 46, 46, 46, 46, 35, 36, 46, 46, 46, 46, 46, 46, 37, 38, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 39, 46, 46, 46, 46, 46, 46, 46, 40, 41, 46, 46, 46, 46, 46, 46, 42, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 43, 46, 46, 46, 46, 46, 46, 46, 44, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 512 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankSourceWindow24 : checkIndexWindow (checkRankSource 512 codes ranks) 24 22 = true := by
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
    change i < 46 at hi
    by_cases hSource0 : i < 24
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 24 rankSourceWindow0 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 24 22 rankSourceWindow24 (by omega) (by omega)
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
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0x1e
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate89H8Group15
