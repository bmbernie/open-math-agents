import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B166 : Matrix 8 := fromRows 8 #[134, 105, 113, 18, 12, 134, 6, 33]

def tags166_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK166_2 : checkFootprintTags B166 2 tags166_2 = true := by decide +kernel
theorem labelsOK166_2 : checkTagLabels models2 tags166_2 = true := by decide +kernel

def tags166_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 7, 3]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (3, [7, 0, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (3, [5, 1, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (3, [5, 2, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK166_3 : checkFootprintTags B166 3 tags166_3 = true := by decide +kernel
theorem labelsOK166_3 : checkTagLabels models3 tags166_3 = true := by decide +kernel

def tags166_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (3, [0, 1, 7, 4]), (11, [1, 0, 5, 6]), (30, [0, 5, 1, 7]), (13, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [2, 0, 6, 3]), (3, [0, 2, 7, 3]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (11, [2, 0, 5, 6]), (30, [0, 5, 2, 7]), (13, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (12, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (3, [7, 0, 5, 3]), (1, [0, 7, 3, 6]), (0, [0, 4, 5, 6]), (3, [7, 0, 5, 4]), (1, [0, 7, 4, 6]), (3, [7, 0, 5, 6]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [1, 6, 2, 3]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (30, [1, 2, 5, 6]), (11, [5, 1, 2, 7]), (3, [6, 1, 2, 7]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (11, [1, 3, 5, 6]), (13, [1, 5, 7, 3]), (3, [1, 3, 6, 7]), (3, [1, 5, 6, 4]), (3, [5, 1, 7, 4]), (1, [1, 6, 4, 7]), (13, [1, 5, 7, 6]), (13, [2, 4, 3, 5]), (13, [2, 4, 3, 6]), (3, [4, 2, 3, 7]), (3, [2, 5, 6, 3]), (3, [5, 2, 7, 3]), (1, [2, 6, 3, 7]), (11, [2, 4, 5, 6]), (13, [2, 5, 7, 4]), (3, [2, 4, 6, 7]), (13, [2, 5, 7, 6]), (1, [3, 4, 5, 6]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (1, [5, 7, 3, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK166_4 : checkFootprintTags B166 4 tags166_4 = true := by decide +kernel
theorem labelsOK166_4 : checkTagLabels models4 tags166_4 = true := by decide +kernel

def tags166_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [1, 2, 4, 3, 0, 6]), (1260, [0, 3, 4, 2, 1, 7]), (1246, [1, 2, 0, 5, 6, 3]), (3302, [0, 5, 1, 3, 2, 7]), (1197, [0, 1, 6, 2, 3, 7]), (1246, [2, 1, 0, 5, 6, 4]), (3302, [0, 5, 2, 4, 1, 7]), (1197, [0, 2, 6, 1, 4, 7]), (3576, [0, 5, 6, 1, 2, 7]), (1101, [1, 3, 4, 0, 5, 6]), (3298, [1, 7, 3, 4, 0, 5]), (1187, [1, 0, 3, 4, 7, 6]), (1118, [1, 7, 0, 5, 3, 6]), (94, [1, 7, 0, 5, 6, 4]), (1101, [2, 4, 3, 0, 5, 6]), (3298, [2, 7, 4, 3, 0, 5]), (1187, [2, 0, 4, 3, 7, 6]), (94, [2, 7, 0, 5, 6, 3]), (1118, [2, 7, 0, 5, 4, 6]), (76, [7, 3, 4, 0, 5, 6]), (3308, [1, 2, 4, 3, 5, 6]), (1260, [5, 3, 4, 2, 1, 7]), (236, [1, 2, 4, 3, 6, 7]), (1197, [1, 5, 2, 6, 7, 3]), (1197, [2, 5, 1, 6, 7, 4]), (1187, [1, 3, 5, 7, 4, 6]), (1187, [2, 4, 5, 7, 3, 6])]
theorem tagsOK166_6 : checkFootprintTags B166 6 tags166_6 = true := by decide +kernel
theorem labelsOK166_6 : checkTagLabels models6 tags166_6 = true := by decide +kernel


theorem score166_0 : Erdos23Certificate89H8.block0 B166 = (-34668739754739256320000000000000) := by decide +kernel


theorem score166_1 : fastTagged1 B166 tags166_4 + 0 = (-3564854080232354218407486769920) := by decide +kernel


theorem score166_2 : Erdos23Certificate89H8.independentPairScore B166 + (tg3 B166 tags166_6 + 0) = (0) := by decide +kernel


theorem score166_3 : fastTagged4 B166 tags166_4 + 0 = (-866215324979014286282915314560) := by decide +kernel


theorem score166_4 : taggedBlock4 B166 tags166_6 = (46078688819598662972094977088000) := by decide +kernel


theorem score166_5 : Erdos23Certificate89H8.block5 B166 = (925089818348424960000000000000) := by decide +kernel


theorem score166_6 : taggedBlock6 B166 tags166_6 = (83486558258053473600000000000000) := by decide +kernel


theorem score166_7 : taggedBlock7 B166 tags166_6 = (0) := by decide +kernel


theorem score166_8 : fastTagged15 B166 tags166_4 + 0 = (-13674900960618145340075445813120) := by decide +kernel


theorem score166_9 : taggedBlock9 B166 tags166_6 = (-21445926703242104448000000000000) := by decide +kernel


theorem score166_10 : fastTagged21 B166 tags166_4 + 0 = (-18487901044391052826264576469760) := by decide +kernel


theorem score166_11 : taggedBlock11 B166 tags166_6 = (27261835170599498465395542528000) := by decide +kernel


theorem score166_12 : taggedBlock12 B166 tags166_6 = (-14118057854640875520000000000000) := by decide +kernel


theorem score166_13 : memoGram29 B166 tags166_3 + 0 = (-5892903689312724860363198688000) := by decide +kernel


theorem score166_14 : fastTagged30 B166 tags166_4 + 0 = (-18726314979213343172411314801920) := by decide +kernel


theorem score166_15 : fastTagged31 B166 tags166_4 + 0 = (4341545228220245118928240995840) := by decide +kernel


theorem score166_16 : taggedBlock16 B166 tags166_6 = (-4228702521451752960000000000000) := by decide +kernel


theorem score166_17 : memoGram37 B166 tags166_3 + 0 = (-6281478698282948997965565360000) := by decide +kernel


theorem score166_18 : taggedBlock18 B166 tags166_6 = (15745994454947137920000000000000) := by decide +kernel


theorem score166_19 : fastTagged43 B166 tags166_4 + 0 = (-11920866555416967425610615744000) := by decide +kernel


theorem score166_20 : taggedBlock20 B166 tags166_6 = (-7649511790096028160000000000000) := by decide +kernel


theorem score166_21 : memoGram48 B166 tags166_3 + 0 = (-2101193388002959756457152185600) := by decide +kernel


theorem score166_22 : quadFast49 B166 tags166_2 + 0 = (1896345107672724880852887360000) := by decide +kernel


theorem score166_23 : taggedBlock23 B166 tags166_6 = (-2259917612583079680000000000000) := by decide +kernel


theorem score166_24 : memoGram51 B166 tags166_2 + 0 = (-1074558389512727792770969132800) := by decide +kernel


theorem score166_25 : Erdos23Certificate89H8.block25 B166 = (-4606314160006056960000000000000) := by decide +kernel


theorem score166_26 : taggedBlock26 B166 tags166_6 = (0) := by decide +kernel


theorem score166_27 : Erdos23Certificate89H8.compressedBlock27 B166 = (-8249640380219145600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked166 : score (Erdos23Enumeration.matrix 8 0x4231b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B166 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B166 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B166 x y = Erdos23Certificate89H8Core.B166 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B166 symmetric Erdos23Certificate89H8Core.tags166_2  Erdos23Certificate89H8Core.tags166_3  Erdos23Certificate89H8Core.tags166_4  Erdos23Certificate89H8Core.tags166_6
    Erdos23Certificate89H8Core.tagsOK166_2 Erdos23Certificate89H8Core.labelsOK166_2 Erdos23Certificate89H8Core.tagsOK166_3 Erdos23Certificate89H8Core.labelsOK166_3 Erdos23Certificate89H8Core.tagsOK166_4 Erdos23Certificate89H8Core.labelsOK166_4 Erdos23Certificate89H8Core.tagsOK166_6 Erdos23Certificate89H8Core.labelsOK166_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score166_0, Erdos23Certificate89H8Core.score166_1, Erdos23Certificate89H8Core.score166_2, Erdos23Certificate89H8Core.score166_3, Erdos23Certificate89H8Core.score166_4, Erdos23Certificate89H8Core.score166_5, Erdos23Certificate89H8Core.score166_6, Erdos23Certificate89H8Core.score166_7, Erdos23Certificate89H8Core.score166_8, Erdos23Certificate89H8Core.score166_9, Erdos23Certificate89H8Core.score166_10, Erdos23Certificate89H8Core.score166_11, Erdos23Certificate89H8Core.score166_12, Erdos23Certificate89H8Core.score166_13, Erdos23Certificate89H8Core.score166_14, Erdos23Certificate89H8Core.score166_15, Erdos23Certificate89H8Core.score166_16, Erdos23Certificate89H8Core.score166_17, Erdos23Certificate89H8Core.score166_18, Erdos23Certificate89H8Core.score166_19, Erdos23Certificate89H8Core.score166_20, Erdos23Certificate89H8Core.score166_21, Erdos23Certificate89H8Core.score166_22, Erdos23Certificate89H8Core.score166_23, Erdos23Certificate89H8Core.score166_24, Erdos23Certificate89H8Core.score166_25, Erdos23Certificate89H8Core.score166_26, Erdos23Certificate89H8Core.score166_27]
  decide +kernel

end Erdos23Certificate89H8

