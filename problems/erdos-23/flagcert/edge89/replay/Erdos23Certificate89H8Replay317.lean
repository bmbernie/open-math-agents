import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B317 : Matrix 8 := fromRows 8 #[6, 249, 25, 6, 6, 2, 2, 2]

def tags317_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK317_2 : checkFootprintTags B317 2 tags317_2 = true := by decide +kernel
theorem labelsOK317_2 : checkTagLabels models2 tags317_2 = true := by decide +kernel

def tags317_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (1, [1, 6, 2]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (3, [1, 4, 7]), (3, [1, 5, 6]), (3, [1, 5, 7]), (3, [1, 6, 7]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK317_3 : checkFootprintTags B317 3 tags317_3 = true := by decide +kernel
theorem labelsOK317_3 : checkTagLabels models3 tags317_3 = true := by decide +kernel

def tags317_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (13, [0, 1, 6, 2]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (11, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (11, [1, 0, 5, 7]), (11, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (13, [1, 3, 2, 6]), (13, [1, 3, 2, 7]), (13, [1, 4, 2, 5]), (13, [1, 4, 2, 6]), (13, [1, 4, 2, 7]), (3, [1, 5, 6, 2]), (3, [1, 5, 7, 2]), (3, [1, 6, 7, 2]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (11, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (11, [1, 4, 5, 7]), (11, [1, 4, 6, 7]), (11, [1, 5, 6, 7]), (3, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK317_4 : checkFootprintTags B317 4 tags317_4 = true := by decide +kernel
theorem labelsOK317_4 : checkTagLabels models4 tags317_4 = true := by decide +kernel

def tags317_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (1246, [1, 2, 0, 3, 4, 6]), (1246, [1, 2, 0, 3, 4, 7]), (1118, [1, 2, 0, 3, 5, 6]), (1118, [1, 2, 0, 3, 5, 7]), (1118, [1, 2, 0, 3, 6, 7]), (1118, [1, 2, 0, 4, 5, 6]), (1118, [1, 2, 0, 4, 5, 7]), (1118, [1, 2, 0, 4, 6, 7]), (1101, [1, 0, 2, 5, 6, 7]), (1099, [1, 0, 3, 4, 5, 6]), (1099, [1, 0, 3, 4, 5, 7]), (1099, [1, 0, 3, 4, 6, 7]), (1099, [1, 0, 3, 5, 6, 7]), (1099, [1, 0, 4, 5, 6, 7]), (11, [2, 0, 3, 4, 5, 6]), (11, [2, 0, 3, 4, 5, 7]), (11, [2, 0, 3, 4, 6, 7]), (3, [2, 0, 3, 5, 6, 7]), (3, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (1118, [1, 2, 3, 4, 5, 6]), (1118, [1, 2, 3, 4, 5, 7]), (1118, [1, 2, 3, 4, 6, 7]), (1101, [1, 3, 2, 5, 6, 7]), (1101, [1, 4, 2, 5, 6, 7]), (1099, [1, 3, 4, 5, 6, 7]), (3, [2, 3, 4, 5, 6, 7])]
theorem tagsOK317_6 : checkFootprintTags B317 6 tags317_6 = true := by decide +kernel
theorem labelsOK317_6 : checkTagLabels models6 tags317_6 = true := by decide +kernel


theorem score317_0 : Erdos23Certificate89H8.block0 B317 = (-8924626075477432320000000000000) := by decide +kernel


theorem score317_1 : fastTagged1 B317 tags317_4 + 0 = (0) := by decide +kernel


theorem score317_2 : Erdos23Certificate89H8.independentPairScore B317 + (tg3 B317 tags317_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score317_3 : fastTagged4 B317 tags317_4 + 0 = (-14516875126166581263791433165120) := by decide +kernel


theorem score317_4 : taggedBlock4 B317 tags317_6 = (0) := by decide +kernel


theorem score317_5 : Erdos23Certificate89H8.block5 B317 = (1692795801436185600000000000000) := by decide +kernel


theorem score317_6 : taggedBlock6 B317 tags317_6 = (44072971741920401280000000000000) := by decide +kernel


theorem score317_7 : taggedBlock7 B317 tags317_6 = (0) := by decide +kernel


theorem score317_8 : fastTagged15 B317 tags317_4 + 0 = (41502270529013798937665214259200) := by decide +kernel


theorem score317_9 : taggedBlock9 B317 tags317_6 = (0) := by decide +kernel


theorem score317_10 : fastTagged21 B317 tags317_4 + 0 = (30539680793362521098912310393600) := by decide +kernel


theorem score317_11 : taggedBlock11 B317 tags317_6 = (-8066518300890181440000000000000) := by decide +kernel


theorem score317_12 : taggedBlock12 B317 tags317_6 = (0) := by decide +kernel


theorem score317_13 : fastTagged29 B317 tags317_3 + 0 = (12059825289925492490073552489600) := by decide +kernel


theorem score317_14 : fastTagged30 B317 tags317_4 + 0 = (-72249122134743226187965474590720) := by decide +kernel


theorem score317_15 : fastTagged31 B317 tags317_4 + 0 = (8747833916131487624935545361920) := by decide +kernel


theorem score317_16 : taggedBlock16 B317 tags317_6 = (0) := by decide +kernel


theorem score317_17 : fastTagged37 B317 tags317_3 + 0 = (65595073009803728647153139827200) := by decide +kernel


theorem score317_18 : taggedBlock18 B317 tags317_6 = (0) := by decide +kernel


theorem score317_19 : fastTagged43 B317 tags317_4 + 0 = (-1704536909760445032715728848640) := by decide +kernel


theorem score317_20 : taggedBlock20 B317 tags317_6 = (-9413153795843360640000000000000) := by decide +kernel


theorem score317_21 : fastTagged48 B317 tags317_3 + 0 = (-12276627871608040617159073113600) := by decide +kernel


theorem score317_22 : fastTagged49 B317 tags317_2 + 0 = (3311498250973138320767445696000) := by decide +kernel


theorem score317_23 : taggedBlock23 B317 tags317_6 = (-16402627833264288000000000000000) := by decide +kernel


theorem score317_24 : fastTagged51 B317 tags317_2 + 0 = (11959922276011331228740724236800) := by decide +kernel


theorem score317_25 : Erdos23Certificate89H8.block25 B317 = (25875628182476037504000000000000) := by decide +kernel


theorem score317_26 : taggedBlock26 B317 tags317_6 = (-13131522992205414720000000000000) := by decide +kernel


theorem score317_27 : Erdos23Certificate89H8.compressedBlock27 B317 = (-31628369320595974080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked317 : score (Erdos23Enumeration.matrix 8 0x4109b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B317 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B317 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B317 x y = Erdos23Certificate89H8Core.B317 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B317 symmetric Erdos23Certificate89H8Core.tags317_2  Erdos23Certificate89H8Core.tags317_3  Erdos23Certificate89H8Core.tags317_4  Erdos23Certificate89H8Core.tags317_6
    Erdos23Certificate89H8Core.tagsOK317_2 Erdos23Certificate89H8Core.labelsOK317_2 Erdos23Certificate89H8Core.tagsOK317_3 Erdos23Certificate89H8Core.labelsOK317_3 Erdos23Certificate89H8Core.tagsOK317_4 Erdos23Certificate89H8Core.labelsOK317_4 Erdos23Certificate89H8Core.tagsOK317_6 Erdos23Certificate89H8Core.labelsOK317_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score317_0, Erdos23Certificate89H8Core.score317_1, Erdos23Certificate89H8Core.score317_2, Erdos23Certificate89H8Core.score317_3, Erdos23Certificate89H8Core.score317_4, Erdos23Certificate89H8Core.score317_5, Erdos23Certificate89H8Core.score317_6, Erdos23Certificate89H8Core.score317_7, Erdos23Certificate89H8Core.score317_8, Erdos23Certificate89H8Core.score317_9, Erdos23Certificate89H8Core.score317_10, Erdos23Certificate89H8Core.score317_11, Erdos23Certificate89H8Core.score317_12, Erdos23Certificate89H8Core.score317_13, Erdos23Certificate89H8Core.score317_14, Erdos23Certificate89H8Core.score317_15, Erdos23Certificate89H8Core.score317_16, Erdos23Certificate89H8Core.score317_17, Erdos23Certificate89H8Core.score317_18, Erdos23Certificate89H8Core.score317_19, Erdos23Certificate89H8Core.score317_20, Erdos23Certificate89H8Core.score317_21, Erdos23Certificate89H8Core.score317_22, Erdos23Certificate89H8Core.score317_23, Erdos23Certificate89H8Core.score317_24, Erdos23Certificate89H8Core.score317_25, Erdos23Certificate89H8Core.score317_26, Erdos23Certificate89H8Core.score317_27]
  decide +kernel

end Erdos23Certificate89H8
