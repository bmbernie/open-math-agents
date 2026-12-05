import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B178 : Matrix 8 := fromRows 8 #[198, 41, 49, 82, 12, 134, 9, 33]

def tags178_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK178_2 : checkFootprintTags B178 2 tags178_2 = true := by decide +kernel
theorem labelsOK178_2 : checkTagLabels models2 tags178_2 = true := by decide +kernel

def tags178_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (3, [6, 0, 3]), (1, [0, 7, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 7, 4]), (1, [0, 6, 5]), (3, [7, 0, 5]), (3, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [3, 6, 2]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (3, [5, 2, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 4, 7]), (1, [3, 6, 5]), (1, [5, 7, 3]), (1, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK178_3 : checkFootprintTags B178 3 tags178_3 = true := by decide +kernel
theorem labelsOK178_3 : checkTagLabels models3 tags178_3 = true := by decide +kernel

def tags178_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (13, [0, 1, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (3, [0, 1, 7, 4]), (13, [0, 1, 5, 6]), (30, [0, 5, 1, 7]), (11, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [0, 6, 3, 2]), (3, [0, 2, 7, 3]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 2, 5, 6]), (30, [0, 5, 2, 7]), (11, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (13, [3, 6, 0, 4]), (12, [0, 3, 4, 7]), (3, [6, 0, 3, 5]), (3, [7, 0, 5, 3]), (13, [0, 6, 3, 7]), (1, [0, 6, 4, 5]), (3, [7, 0, 5, 4]), (3, [0, 6, 7, 4]), (13, [0, 7, 5, 6]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (3, [3, 1, 6, 2]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (11, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 3, 6, 5]), (13, [1, 5, 7, 3]), (3, [3, 1, 6, 7]), (1, [1, 5, 4, 6]), (3, [5, 1, 7, 4]), (0, [1, 4, 6, 7]), (3, [5, 1, 7, 6]), (13, [2, 4, 3, 5]), (13, [3, 4, 2, 6]), (3, [4, 2, 3, 7]), (12, [2, 3, 6, 5]), (3, [5, 2, 7, 3]), (1, [3, 6, 2, 7]), (3, [2, 4, 5, 6]), (13, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (3, [5, 2, 7, 6]), (3, [3, 4, 6, 5]), (12, [3, 5, 7, 4]), (3, [3, 4, 6, 7]), (12, [3, 5, 7, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK178_4 : checkFootprintTags B178 4 tags178_4 = true := by decide +kernel
theorem labelsOK178_4 : checkTagLabels models4 tags178_4 = true := by decide +kernel

def tags178_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [0, 3, 4, 2, 1, 6]), (1260, [0, 3, 4, 2, 1, 7]), (3448, [0, 3, 5, 1, 2, 6]), (3302, [0, 5, 1, 3, 2, 7]), (1118, [0, 3, 1, 6, 2, 7]), (1197, [0, 2, 5, 1, 4, 6]), (3302, [0, 5, 2, 4, 1, 7]), (1101, [0, 2, 4, 1, 6, 7]), (1246, [0, 5, 1, 2, 7, 6]), (1197, [1, 3, 6, 0, 4, 5]), (3298, [1, 7, 3, 4, 0, 5]), (1182, [0, 3, 1, 6, 4, 7]), (3448, [0, 3, 5, 1, 7, 6]), (94, [0, 5, 1, 7, 6, 4]), (1260, [2, 3, 6, 0, 4, 5]), (3298, [2, 7, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 6, 7]), (3298, [0, 5, 6, 3, 2, 7]), (1197, [0, 2, 5, 7, 4, 6]), (1196, [3, 7, 0, 6, 5, 4]), (1260, [3, 2, 5, 1, 4, 6]), (1260, [5, 3, 4, 2, 1, 7]), (77, [3, 4, 2, 1, 6, 7]), (1110, [5, 3, 1, 6, 2, 7]), (77, [5, 2, 4, 1, 7, 6]), (1110, [3, 5, 1, 7, 4, 6]), (1196, [3, 5, 2, 4, 7, 6])]
theorem tagsOK178_6 : checkFootprintTags B178 6 tags178_6 = true := by decide +kernel
theorem labelsOK178_6 : checkTagLabels models6 tags178_6 = true := by decide +kernel


theorem score178_0 : Erdos23Certificate89H8.block0 B178 = (-34668739754739256320000000000000) := by decide +kernel


theorem score178_1 : fastTagged1 B178 tags178_4 + 0 = (4772749230760709015543560665600) := by decide +kernel


theorem score178_2 : Erdos23Certificate89H8.independentPairScore B178 + (tg3 B178 tags178_6 + 0) = (0) := by decide +kernel


theorem score178_3 : fastTagged4 B178 tags178_4 + 0 = (-815819584395410906645468867040) := by decide +kernel


theorem score178_4 : taggedBlock4 B178 tags178_6 = (0) := by decide +kernel


theorem score178_5 : Erdos23Certificate89H8.block5 B178 = (376965981348485760000000000000) := by decide +kernel


theorem score178_6 : taggedBlock6 B178 tags178_6 = (3564976678464890431256177664000) := by decide +kernel


theorem score178_7 : taggedBlock7 B178 tags178_6 = (0) := by decide +kernel


theorem score178_8 : fastTagged15 B178 tags178_4 + 0 = (12812323330559132451958859280000) := by decide +kernel


theorem score178_9 : taggedBlock9 B178 tags178_6 = (3371900735303543520000000000000) := by decide +kernel


theorem score178_10 : fastTagged21 B178 tags178_4 + 0 = (2058997226609178201231169320960) := by decide +kernel


theorem score178_11 : taggedBlock11 B178 tags178_6 = (-13417367427213177205448903232000) := by decide +kernel


theorem score178_12 : taggedBlock12 B178 tags178_6 = (23111410091338682222506356960000) := by decide +kernel


theorem score178_13 : memoGram29 B178 tags178_3 + 0 = (3915632475383899241620552780800) := by decide +kernel


theorem score178_14 : fastTagged30 B178 tags178_4 + 0 = (1799521288489092328256414545920) := by decide +kernel


theorem score178_15 : fastTagged31 B178 tags178_4 + 0 = (-4127957090779305387590256990720) := by decide +kernel


theorem score178_16 : taggedBlock16 B178 tags178_6 = (1770215970024754560000000000000) := by decide +kernel


theorem score178_17 : memoGram37 B178 tags178_3 + 0 = (9731074673717006701347183312000) := by decide +kernel


theorem score178_18 : taggedBlock18 B178 tags178_6 = (19214641052931582720000000000000) := by decide +kernel


theorem score178_19 : fastTagged43 B178 tags178_4 + 0 = (2486011181189744632988991651840) := by decide +kernel


theorem score178_20 : taggedBlock20 B178 tags178_6 = (-8073532485989752320000000000000) := by decide +kernel


theorem score178_21 : memoGram48 B178 tags178_3 + 0 = (1237082414816050980238118534400) := by decide +kernel


theorem score178_22 : quadFast49 B178 tags178_2 + 0 = (-383994751921075012024581120000) := by decide +kernel


theorem score178_23 : taggedBlock23 B178 tags178_6 = (-91125710184801600000000000000) := by decide +kernel


theorem score178_24 : memoGram51 B178 tags178_2 + 0 = (579170007904861488910860172800) := by decide +kernel


theorem score178_25 : Erdos23Certificate89H8.block25 B178 = (-16840536028694066304000000000000) := by decide +kernel


theorem score178_26 : taggedBlock26 B178 tags178_6 = (0) := by decide +kernel


theorem score178_27 : Erdos23Certificate89H8.compressedBlock27 B178 = (-12487108187374128000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked178 : score (Erdos23Enumeration.matrix 8 0x4249b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B178 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B178 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B178 x y = Erdos23Certificate89H8Core.B178 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B178 symmetric Erdos23Certificate89H8Core.tags178_2  Erdos23Certificate89H8Core.tags178_3  Erdos23Certificate89H8Core.tags178_4  Erdos23Certificate89H8Core.tags178_6
    Erdos23Certificate89H8Core.tagsOK178_2 Erdos23Certificate89H8Core.labelsOK178_2 Erdos23Certificate89H8Core.tagsOK178_3 Erdos23Certificate89H8Core.labelsOK178_3 Erdos23Certificate89H8Core.tagsOK178_4 Erdos23Certificate89H8Core.labelsOK178_4 Erdos23Certificate89H8Core.tagsOK178_6 Erdos23Certificate89H8Core.labelsOK178_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score178_0, Erdos23Certificate89H8Core.score178_1, Erdos23Certificate89H8Core.score178_2, Erdos23Certificate89H8Core.score178_3, Erdos23Certificate89H8Core.score178_4, Erdos23Certificate89H8Core.score178_5, Erdos23Certificate89H8Core.score178_6, Erdos23Certificate89H8Core.score178_7, Erdos23Certificate89H8Core.score178_8, Erdos23Certificate89H8Core.score178_9, Erdos23Certificate89H8Core.score178_10, Erdos23Certificate89H8Core.score178_11, Erdos23Certificate89H8Core.score178_12, Erdos23Certificate89H8Core.score178_13, Erdos23Certificate89H8Core.score178_14, Erdos23Certificate89H8Core.score178_15, Erdos23Certificate89H8Core.score178_16, Erdos23Certificate89H8Core.score178_17, Erdos23Certificate89H8Core.score178_18, Erdos23Certificate89H8Core.score178_19, Erdos23Certificate89H8Core.score178_20, Erdos23Certificate89H8Core.score178_21, Erdos23Certificate89H8Core.score178_22, Erdos23Certificate89H8Core.score178_23, Erdos23Certificate89H8Core.score178_24, Erdos23Certificate89H8Core.score178_25, Erdos23Certificate89H8Core.score178_26, Erdos23Certificate89H8Core.score178_27]
  decide +kernel

end Erdos23Certificate89H8

