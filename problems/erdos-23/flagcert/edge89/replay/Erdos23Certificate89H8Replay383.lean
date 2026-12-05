import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B383 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 38, 25, 128, 64]

def tags383_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK383_2 : checkFootprintTags B383 2 tags383_2 = true := by decide +kernel
theorem labelsOK383_2 : checkTagLabels models2 tags383_2 = true := by decide +kernel

def tags383_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [5, 0, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK383_3 : checkFootprintTags B383 3 tags383_3 = true := by decide +kernel
theorem labelsOK383_3 : checkTagLabels models3 tags383_3 = true := by decide +kernel

def tags383_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (12, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (12, [0, 6, 7, 2]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (1, [6, 7, 0, 3]), (3, [5, 0, 4, 6]), (3, [5, 0, 4, 7]), (1, [6, 7, 0, 4]), (12, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (30, [1, 5, 3, 4]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (12, [1, 6, 7, 3]), (3, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (12, [1, 6, 7, 4]), (1, [6, 7, 1, 5]), (30, [2, 5, 3, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (12, [2, 6, 7, 3]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (12, [2, 6, 7, 4]), (1, [6, 7, 2, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (12, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK383_4 : checkFootprintTags B383 4 tags383_4 = true := by decide +kernel
theorem labelsOK383_4 : checkTagLabels models4 tags383_4 = true := by decide +kernel

def tags383_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (222, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (3296, [0, 3, 6, 7, 1, 2]), (222, [0, 4, 1, 2, 5, 6]), (222, [0, 4, 1, 2, 5, 7]), (3296, [0, 4, 6, 7, 1, 2]), (1100, [0, 6, 7, 1, 2, 5]), (222, [1, 5, 0, 3, 4, 6]), (222, [1, 5, 0, 3, 4, 7]), (1100, [1, 6, 7, 0, 3, 4]), (3296, [0, 3, 6, 7, 1, 5]), (3296, [0, 4, 6, 7, 1, 5]), (222, [2, 5, 0, 3, 4, 6]), (222, [2, 5, 0, 3, 4, 7]), (1100, [2, 6, 7, 0, 3, 4]), (3296, [0, 3, 6, 7, 2, 5]), (3296, [0, 4, 6, 7, 2, 5]), (1100, [5, 6, 7, 0, 3, 4]), (222, [3, 4, 1, 2, 5, 6]), (222, [3, 4, 1, 2, 5, 7]), (3296, [1, 2, 6, 7, 3, 4]), (1100, [3, 6, 7, 1, 2, 5]), (1100, [4, 6, 7, 1, 2, 5]), (3296, [1, 5, 6, 7, 3, 4]), (3296, [2, 5, 6, 7, 3, 4])]
theorem tagsOK383_6 : checkFootprintTags B383 6 tags383_6 = true := by decide +kernel
theorem labelsOK383_6 : checkTagLabels models6 tags383_6 = true := by decide +kernel


theorem score383_0 : Erdos23Certificate89H8.block0 B383 = (-21796682915108344320000000000000) := by decide +kernel


theorem score383_1 : fastTagged1 B383 tags383_4 + 0 = (43488412076038365969019298380800) := by decide +kernel


theorem score383_2 : Erdos23Certificate89H8.independentPairScore B383 + (tg3 B383 tags383_6 + 0) = (0) := by decide +kernel


theorem score383_3 : fastTagged4 B383 tags383_4 + 0 = (6872659026368763453412316083200) := by decide +kernel


theorem score383_4 : taggedBlock4 B383 tags383_6 = (75790001062534244838871647744000) := by decide +kernel


theorem score383_5 : Erdos23Certificate89H8.block5 B383 = (1377480300558405120000000000000) := by decide +kernel


theorem score383_6 : taggedBlock6 B383 tags383_6 = (-99338457340780561314590699520000) := by decide +kernel


theorem score383_7 : taggedBlock7 B383 tags383_6 = (0) := by decide +kernel


theorem score383_8 : fastTagged15 B383 tags383_4 + 0 = (-50446320093401413449318100807680) := by decide +kernel


theorem score383_9 : taggedBlock9 B383 tags383_6 = (0) := by decide +kernel


theorem score383_10 : fastTagged21 B383 tags383_4 + 0 = (0) := by decide +kernel


theorem score383_11 : taggedBlock11 B383 tags383_6 = (0) := by decide +kernel


theorem score383_12 : taggedBlock12 B383 tags383_6 = (0) := by decide +kernel


theorem score383_13 : fastTagged29 B383 tags383_3 + 0 = (0) := by decide +kernel


theorem score383_14 : fastTagged30 B383 tags383_4 + 0 = (2199517089045562812412709222400) := by decide +kernel


theorem score383_15 : fastTagged31 B383 tags383_4 + 0 = (81942386833873046926261869212160) := by decide +kernel


theorem score383_16 : taggedBlock16 B383 tags383_6 = (37662751830326389638179616000000) := by decide +kernel


theorem score383_17 : fastTagged37 B383 tags383_3 + 0 = (-26763390332136432906599539872000) := by decide +kernel


theorem score383_18 : taggedBlock18 B383 tags383_6 = (-23266697632482427200000000000000) := by decide +kernel


theorem score383_19 : fastTagged43 B383 tags383_4 + 0 = (431835415194942997740346521600) := by decide +kernel


theorem score383_20 : taggedBlock20 B383 tags383_6 = (0) := by decide +kernel


theorem score383_21 : fastTagged48 B383 tags383_3 + 0 = (-4233063736671048689817150374400) := by decide +kernel


theorem score383_22 : fastTagged49 B383 tags383_2 + 0 = (-8015830972954895980116589824000) := by decide +kernel


theorem score383_23 : taggedBlock23 B383 tags383_6 = (0) := by decide +kernel


theorem score383_24 : fastTagged51 B383 tags383_2 + 0 = (3114592278315354329435286220800) := by decide +kernel


theorem score383_25 : Erdos23Certificate89H8.block25 B383 = (-23389061412206907648000000000000) := by decide +kernel


theorem score383_26 : taggedBlock26 B383 tags383_6 = (0) := by decide +kernel


theorem score383_27 : Erdos23Certificate89H8.compressedBlock27 B383 = (0) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked383 : score (Erdos23Enumeration.matrix 8 0x80065b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B383 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B383 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B383 x y = Erdos23Certificate89H8Core.B383 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B383 symmetric Erdos23Certificate89H8Core.tags383_2  Erdos23Certificate89H8Core.tags383_3  Erdos23Certificate89H8Core.tags383_4  Erdos23Certificate89H8Core.tags383_6
    Erdos23Certificate89H8Core.tagsOK383_2 Erdos23Certificate89H8Core.labelsOK383_2 Erdos23Certificate89H8Core.tagsOK383_3 Erdos23Certificate89H8Core.labelsOK383_3 Erdos23Certificate89H8Core.tagsOK383_4 Erdos23Certificate89H8Core.labelsOK383_4 Erdos23Certificate89H8Core.tagsOK383_6 Erdos23Certificate89H8Core.labelsOK383_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score383_0, Erdos23Certificate89H8Core.score383_1, Erdos23Certificate89H8Core.score383_2, Erdos23Certificate89H8Core.score383_3, Erdos23Certificate89H8Core.score383_4, Erdos23Certificate89H8Core.score383_5, Erdos23Certificate89H8Core.score383_6, Erdos23Certificate89H8Core.score383_7, Erdos23Certificate89H8Core.score383_8, Erdos23Certificate89H8Core.score383_9, Erdos23Certificate89H8Core.score383_10, Erdos23Certificate89H8Core.score383_11, Erdos23Certificate89H8Core.score383_12, Erdos23Certificate89H8Core.score383_13, Erdos23Certificate89H8Core.score383_14, Erdos23Certificate89H8Core.score383_15, Erdos23Certificate89H8Core.score383_16, Erdos23Certificate89H8Core.score383_17, Erdos23Certificate89H8Core.score383_18, Erdos23Certificate89H8Core.score383_19, Erdos23Certificate89H8Core.score383_20, Erdos23Certificate89H8Core.score383_21, Erdos23Certificate89H8Core.score383_22, Erdos23Certificate89H8Core.score383_23, Erdos23Certificate89H8Core.score383_24, Erdos23Certificate89H8Core.score383_25, Erdos23Certificate89H8Core.score383_26, Erdos23Certificate89H8Core.score383_27]
  decide +kernel

end Erdos23Certificate89H8
