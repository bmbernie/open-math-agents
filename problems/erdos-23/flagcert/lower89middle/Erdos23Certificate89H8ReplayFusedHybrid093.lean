import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B93 : Matrix 8 := fromRows 8 #[134, 73, 81, 34, 36, 24, 6, 1]

def tags93_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK93_2 : checkFootprintTags B93 2 tags93_2 = true := by decide +kernel
theorem labelsOK93_2 : checkTagLabels models2 tags93_2 = true := by decide +kernel

def tags93_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [0, 7, 3]), (1, [4, 5, 0]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK93_3 : checkFootprintTags B93 3 tags93_3 = true := by decide +kernel
theorem labelsOK93_3 : checkTagLabels models3 tags93_3 = true := by decide +kernel

def tags93_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (3, [0, 1, 7, 4]), (3, [1, 0, 6, 5]), (3, [0, 1, 7, 5]), (13, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (3, [0, 2, 7, 3]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (3, [0, 2, 7, 5]), (13, [0, 2, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (1, [0, 7, 3, 4]), (1, [3, 5, 0, 6]), (12, [0, 3, 5, 7]), (1, [0, 7, 3, 6]), (1, [4, 5, 0, 6]), (12, [0, 4, 5, 7]), (1, [0, 7, 4, 6]), (1, [0, 7, 5, 6]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (1, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (3, [3, 1, 5, 7]), (3, [1, 3, 6, 7]), (12, [1, 4, 5, 6]), (1, [4, 5, 1, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (1, [2, 4, 3, 7]), (12, [2, 3, 5, 6]), (1, [3, 5, 2, 7]), (1, [2, 6, 3, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK93_4 : checkFootprintTags B93 4 tags93_4 = true := by decide +kernel
theorem labelsOK93_4 : checkTagLabels models4 tags93_4 = true := by decide +kernel

def tags93_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (1187, [0, 1, 2, 4, 3, 7]), (3298, [1, 2, 3, 5, 0, 6]), (1110, [0, 3, 1, 5, 2, 7]), (1197, [0, 1, 6, 2, 3, 7]), (3298, [2, 1, 4, 5, 0, 6]), (1110, [0, 4, 2, 5, 1, 7]), (1197, [0, 2, 6, 1, 4, 7]), (94, [0, 6, 1, 2, 7, 5]), (1110, [1, 5, 3, 4, 0, 6]), (1196, [0, 5, 3, 1, 4, 7]), (77, [1, 0, 7, 3, 6, 4]), (1187, [1, 0, 3, 5, 7, 6]), (1185, [0, 1, 4, 5, 6, 7]), (1110, [2, 5, 4, 3, 0, 6]), (1196, [0, 5, 4, 2, 3, 7]), (77, [2, 0, 7, 4, 6, 3]), (1185, [0, 2, 3, 5, 6, 7]), (1187, [2, 0, 4, 5, 7, 6]), (76, [5, 0, 7, 3, 4, 6]), (3440, [1, 2, 5, 4, 3, 6]), (86, [3, 4, 5, 2, 1, 7]), (86, [1, 2, 6, 4, 3, 7]), (86, [3, 6, 1, 2, 5, 7]), (86, [4, 6, 2, 1, 5, 7]), (86, [1, 5, 3, 4, 6, 7]), (86, [2, 5, 4, 3, 6, 7])]
theorem tagsOK93_6 : checkFootprintTags B93 6 tags93_6 = true := by decide +kernel
theorem labelsOK93_6 : checkTagLabels models6 tags93_6 = true := by decide +kernel


theorem score93_0 : Erdos23Certificate89H8.block0 B93 = (-8924626075477432320000000000000) := by decide +kernel


theorem score93_1 : fastTagged1 B93 tags93_4 + 0 = (-3825894990822641059139099015040) := by decide +kernel


theorem score93_2 : Erdos23Certificate89H8.independentPairScore B93 + (tg3 B93 tags93_6 + 0) = (0) := by decide +kernel


theorem score93_3 : fastTagged4 B93 tags93_4 + 0 = (-485790042381911469196782849600) := by decide +kernel


theorem score93_4 : taggedBlock4 B93 tags93_6 = (0) := by decide +kernel


theorem score93_5 : Erdos23Certificate89H8.block5 B93 = (-175912240530660480000000000000) := by decide +kernel


theorem score93_6 : taggedBlock6 B93 tags93_6 = (0) := by decide +kernel


theorem score93_7 : taggedBlock7 B93 tags93_6 = (8444654176368550347609228288000) := by decide +kernel


theorem score93_8 : fastTagged15 B93 tags93_4 + 0 = (-3114841984794058373378610387840) := by decide +kernel


theorem score93_9 : taggedBlock9 B93 tags93_6 = (36133823998905272640000000000000) := by decide +kernel


theorem score93_10 : fastTagged21 B93 tags93_4 + 0 = (-5708661489959108855209878205440) := by decide +kernel


theorem score93_11 : taggedBlock11 B93 tags93_6 = (-9123577142775757733939712768000) := by decide +kernel


theorem score93_12 : taggedBlock12 B93 tags93_6 = (-13505275177001212413225928896000) := by decide +kernel


theorem score93_13 : memoGram29 B93 tags93_3 + 0 = (1303874702980965978947676345600) := by decide +kernel


theorem score93_14 : fusedGram30 B93 tags93_4 + 0 = (18509641692666056656077530373120) := by decide +kernel


theorem score93_15 : fastTagged31 B93 tags93_4 + 0 = (6905349717132120270184800952320) := by decide +kernel


theorem score93_16 : taggedBlock16 B93 tags93_6 = (-6371248209056106539600251584000) := by decide +kernel


theorem score93_17 : memoGram37 B93 tags93_3 + 0 = (-5332477257752138032029190761600) := by decide +kernel


theorem score93_18 : taggedBlock18 B93 tags93_6 = (-6002205473615218560000000000000) := by decide +kernel


theorem score93_19 : fastTagged43 B93 tags93_4 + 0 = (2094251257713665972391829793280) := by decide +kernel


theorem score93_20 : taggedBlock20 B93 tags93_6 = (-9967714639531608960000000000000) := by decide +kernel


theorem score93_21 : memoGram48 B93 tags93_3 + 0 = (2370385860321095894280174124800) := by decide +kernel


theorem score93_22 : quadFast49 B93 tags93_2 + 0 = (-2909205942839646506447906592000) := by decide +kernel


theorem score93_23 : taggedBlock23 B93 tags93_6 = (0) := by decide +kernel


theorem score93_24 : memoGram51 B93 tags93_2 + 0 = (-345130544003473404817356038400) := by decide +kernel


theorem score93_25 : Erdos23Certificate89H8.block25 B93 = (-507435693811466112000000000000) := by decide +kernel


theorem score93_26 : taggedBlock26 B93 tags93_6 = (0) := by decide +kernel


theorem score93_27 : Erdos23Certificate89H8.compressedBlock27 B93 = (423130471564489920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked93 : score (Erdos23Enumeration.matrix 8 0x236113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B93 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B93 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B93 x y = Erdos23Certificate89H8Core.B93 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B93 symmetric Erdos23Certificate89H8Core.tags93_2  Erdos23Certificate89H8Core.tags93_3  Erdos23Certificate89H8Core.tags93_4  Erdos23Certificate89H8Core.tags93_6
    Erdos23Certificate89H8Core.tagsOK93_2 Erdos23Certificate89H8Core.labelsOK93_2 Erdos23Certificate89H8Core.tagsOK93_3 Erdos23Certificate89H8Core.labelsOK93_3 Erdos23Certificate89H8Core.tagsOK93_4 Erdos23Certificate89H8Core.labelsOK93_4 Erdos23Certificate89H8Core.tagsOK93_6 Erdos23Certificate89H8Core.labelsOK93_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score93_0, Erdos23Certificate89H8Core.score93_1, Erdos23Certificate89H8Core.score93_2, Erdos23Certificate89H8Core.score93_3, Erdos23Certificate89H8Core.score93_4, Erdos23Certificate89H8Core.score93_5, Erdos23Certificate89H8Core.score93_6, Erdos23Certificate89H8Core.score93_7, Erdos23Certificate89H8Core.score93_8, Erdos23Certificate89H8Core.score93_9, Erdos23Certificate89H8Core.score93_10, Erdos23Certificate89H8Core.score93_11, Erdos23Certificate89H8Core.score93_12, Erdos23Certificate89H8Core.score93_13, Erdos23Certificate89H8Core.score93_14, Erdos23Certificate89H8Core.score93_15, Erdos23Certificate89H8Core.score93_16, Erdos23Certificate89H8Core.score93_17, Erdos23Certificate89H8Core.score93_18, Erdos23Certificate89H8Core.score93_19, Erdos23Certificate89H8Core.score93_20, Erdos23Certificate89H8Core.score93_21, Erdos23Certificate89H8Core.score93_22, Erdos23Certificate89H8Core.score93_23, Erdos23Certificate89H8Core.score93_24, Erdos23Certificate89H8Core.score93_25, Erdos23Certificate89H8Core.score93_26, Erdos23Certificate89H8Core.score93_27]
  decide +kernel

end Erdos23Certificate89H8
