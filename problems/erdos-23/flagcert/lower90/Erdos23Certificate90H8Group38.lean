import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate90H8Group38
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 24, 25, 34, 36, 37, 38, 40, 41, 48, 49, 56, 57, 68, 70, 72, 73, 80, 81, 88, 89, 102, 104, 105, 112, 113, 120, 121, 136, 144, 145, 152, 272, 280, 408]

def vectors : DenseMomentVectors := [
    (2100779137427641968, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25517, -42999, -25517, 42999, 0, 0, 0, 0, -25517, 42999, 25517, -42999, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (62685959247191993328, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -47724, 14913, 47724, -14913, 0, 0, 0, 0, 47724, -14913, -47724, 14913, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (247553746071013536, #[0, 0, 14244, -4430, 14244, -4430, 11179, 32615, -14244, 4430, -14244, 4430, -11179, -32615, -27923, 11647, 28579, -15779, 0, 0, 0, 0, 2817, -9575, -27923, -15779, 0, 0, 0, 0, 2817, -9575, -12541, -2817, 9575, -2817, 9575, 0, 0, 27923, -11647, -28579, 15779, 27923, 15779, 12541]),
    (1715695583942048016, #[0, 0, 45542, -33462, -45542, 33462, 0, 0, -15029, 11042, 15029, -11042, 0, 0, -15769, 0, 0, 19754, 3864, -8410, 7671, -16695, -7056, 15647, 15769, -19754, -7671, 16695, -3864, 8410, 7056, -15647, 0, 2329, -5163, -2329, 5163, 0, 0, 5204, 0, 0, -6519, -5204, 6519, 0]),
    (4718246729331475296, #[0, 0, 4474, -11648, 4474, -11648, -2124, -17535, -4474, 11648, -4474, 11648, 2124, 17535, 35407, -4600, -35424, 11631, 0, 0, 0, 0, -12449, 895, 35407, 11631, 0, 0, 0, 0, -12449, 895, -3359, 12449, -895, 12449, -895, 0, 0, -35407, 4600, 35424, -11631, -35407, -11631, 3359]),
    (17585728288185321264, #[0, 0, -33458, 34754, 33458, -34754, 0, 0, -5154, 5353, 5154, -5353, 0, 0, 5969, 0, 0, -31808, -1933, -762, -1417, -558, 38252, 6303, -5969, 31808, 1417, 558, 1933, 762, -38252, -6303, 0, 5892, 971, -5892, -971, 0, 0, 919, 0, 0, -4899, -919, 4899, 0]),
    (4426004077969395504, #[0, 0, -10010, 15322, -10010, 15322, 13992, 13936, 10010, -15322, 10010, -15322, -13992, -13936, -18462, 16374, 35159, -8702, 0, 0, 0, 0, -3895, -16936, -18462, -8702, 0, 0, 0, 0, -3895, -16936, -31601, 3895, 16936, 3895, 16936, 0, 0, 18462, -16374, -35159, 8702, 18462, 8702, 31601]),
    (674852655179740224, #[0, 0, 16958, -28225, -16958, 28225, 0, 0, -23371, 38898, 23371, -38898, 0, 0, 4077, 0, 0, -1595, -1033, -178, 6497, 1121, -19718, 14731, -4077, 1595, -6497, -1121, 1033, 178, 19718, -14731, 0, 27174, -20302, -27174, 20302, 0, 0, -5618, 0, 0, 2198, 5618, -2198, 0]),
    (11930648579997075456, #[0, 0, -10234, 11625, 10234, -11625, 0, 0, -28163, 31988, 28163, -31988, 0, 0, -2164, 0, 0, 8532, -2302, -12526, 1075, 5849, 5599, 14544, 2164, -8532, -1075, -5849, 2302, 12526, -5599, -14544, 0, 15407, 40022, -15407, -40022, 0, 0, -5955, 0, 0, 23478, 5955, -23478, 0]),
    (2561929245358852512, #[0, 0, 1164, 148, -1164, -148, 0, 0, 14608, 1860, -14608, -1860, 0, 0, 441, 0, 0, 2170, -10072, -16298, 8586, 13893, -1645, 4307, -441, -2170, -8586, -13893, 10072, 16298, 1645, -4307, 0, -20650, 54064, 20650, -54064, 0, 0, 5541, 0, 0, 27236, -5541, -27236, 0]),
    (2596268022293591712, #[14792, -11712, -1269, 13583, -1269, 13583, -2424, -10975, -1269, 13583, -1269, 13583, -2424, -10975, 8574, -92, 1861, 9580, -4746, -3396, -4746, -3396, -27346, 12618, 8574, 9580, -4746, -3396, -4746, -3396, -27346, 12618, 23135, -27346, 12618, -27346, 12618, 1511, -56051, 8574, -92, 1861, 9580, 8574, 9580, 23135]),
    (15925609875403165872, #[0, 0, -23360, 10444, -23360, 10444, -7810, 37385, 23360, -10444, 23360, -10444, 7810, -37385, -3433, -19450, 33652, -14348, 0, 0, 0, 0, 8334, -7443, -3433, -14348, 0, 0, 0, 0, 8334, -7443, -6007, -8334, 7443, -8334, 7443, 0, 0, 3433, 19450, -33652, 14348, 3433, 14348, 6007]),
    (23129977677209035248, #[0, 0, -47579, 5669, 47579, -5669, 0, 0, 16034, -1910, -16034, 1910, 0, 0, 13402, 0, 0, 8575, -1534, 1508, -3093, 3040, 25060, -35944, -13402, -8575, 3093, -3040, 1534, -1508, -25060, 35944, 0, -8445, 12113, 8445, -12113, 0, 0, -4517, 0, 0, -2890, 4517, 2890, 0]),
    (10033247226566150400, #[14199, 38846, -9259, -12869, -9259, -12869, -3758, 1156, -9259, -12869, -9259, -12869, -3758, 1156, -8822, -9046, 31421, 16356, -2420, 8879, -2420, 8879, 848, -19778, -8822, 16356, -2420, 8879, -2420, 8879, 848, -19778, 6283, 848, -19778, 848, -19778, -35683, -21795, -8822, -9046, 31421, 16356, -8822, 16356, 6283]),
    (489301206873214560, #[-14848, 21550, 5432, 12013, 5432, 12013, -14163, 4793, 5432, 12013, 5432, 12013, -14163, 4793, 16387, 9235, -541, 5003, -13733, -6922, -13733, -6922, -19417, 4205, 16387, 5003, -13733, -6922, -13733, -6922, -19417, 4205, 24789, -19417, 4205, -19417, 4205, 12585, -53993, 16387, 9235, -541, 5003, 16387, 5003, 24789]),
    (6617673572150460336, #[36203, -30335, -7616, -475, -7616, -475, 11581, -24615, -7616, -475, -7616, -475, 11581, -24615, -17873, -3233, 27353, 10770, 2171, 3760, 2171, 3760, -9496, 8609, -17873, 10770, 2171, 3760, 2171, 3760, -9496, 8609, -2803, -9496, 8609, -9496, 8609, -14643, -42829, -17873, -3233, 27353, 10770, -17873, 10770, -2803]),
    (17386360207132838592, #[0, 0, 10757, 13486, 10757, 13486, 34040, 6021, -10757, -13486, -10757, -13486, -34040, -6021, 6491, 8544, -3954, -5686, 0, 0, 0, 0, -16611, -11423, 6491, -5686, 0, 0, 0, 0, -16611, -11423, -46470, 16611, 11423, 16611, 11423, 0, 0, -6491, -8544, 3954, 5686, -6491, 5686, 46470]),
    (5013315805782417408, #[40890, -14621, 3155, 13329, 3155, 13329, -14286, -37219, 3155, 13329, 3155, 13329, -14286, -37219, -7309, -2042, 3181, 7254, 706, 728, 706, 728, -18838, 12924, -7309, 7254, 706, 728, 706, 728, -18838, 12924, 24209, -18838, 12924, -18838, 12924, 4580, -21154, -7309, -2042, 3181, 7254, -7309, 7254, 24209]),
    (1857073800896534880, #[21076, -46387, -1508, 14756, -1508, 14756, -2854, -14481, -1508, 14756, -1508, 14756, -2854, -14481, -7495, -540, 5141, -6253, 11092, -16173, 11092, -16173, -15342, 20017, -7495, -6253, 11092, -16173, 11092, -16173, -15342, 20017, 23709, -15342, 20017, -15342, 20017, 13233, -16485, -7495, -540, 5141, -6253, -7495, -6253, 23709]),
    (797818464884494944, #[-10505, 12422, 11800, 11959, 11800, 11959, 4038, -22217, 11800, 11959, 11800, 11959, 4038, -22217, -6081, 23912, -4133, 3071, -4369, -9124, -4369, -9124, -25053, 17558, -6081, 3071, -4369, -9124, -4369, -9124, -25053, 17558, 17115, -25053, 17558, -25053, 17558, 27635, -26842, -6081, 23912, -4133, 3071, -6081, 3071, 17115]),
    (4441974410951775984, #[0, 0, -1112, -1056, -1112, -1056, 2106, -31316, 1112, 1056, 1112, 1056, -2106, 31316, 8296, 30230, -36069, 24344, 0, 0, 0, 0, -4455, 2994, 8296, 24344, 0, 0, 0, 0, -4455, 2994, -20366, 4455, -2994, 4455, -2994, 0, 0, -8296, -30230, 36069, -24344, -8296, -24344, 20366])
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

def group : EvaluatedRootGroup 25 8 90 90 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0x1e
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate90H8Group38
