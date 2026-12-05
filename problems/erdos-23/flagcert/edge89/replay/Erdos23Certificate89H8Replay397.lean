import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B397 : Matrix 8 := fromRows 8 #[38, 217, 89, 38, 38, 153, 6, 34]

def tags397_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK397_2 : checkFootprintTags B397 2 tags397_2 = true := by decide +kernel
theorem labelsOK397_2 : checkTagLabels models2 tags397_2 = true := by decide +kernel

def tags397_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [5, 0, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (3, [5, 0, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (3, [1, 4, 7]), (1, [1, 6, 5]), (3, [7, 1, 5]), (3, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (3, [5, 4, 7]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK397_3 : checkFootprintTags B397 3 tags397_3 = true := by decide +kernel
theorem labelsOK397_3 : checkTagLabels models3 tags397_3 = true := by decide +kernel

def tags397_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (11, [1, 0, 4, 7]), (13, [0, 1, 6, 5]), (30, [0, 7, 1, 5]), (11, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 6, 5]), (13, [0, 5, 7, 2]), (3, [2, 0, 6, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (11, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 4, 6]), (11, [5, 0, 4, 7]), (0, [0, 4, 6, 7]), (3, [5, 0, 7, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (13, [1, 3, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (13, [1, 4, 2, 7]), (3, [6, 1, 2, 5]), (3, [7, 1, 5, 2]), (13, [1, 6, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (30, [1, 5, 3, 7]), (11, [1, 3, 6, 7]), (13, [1, 4, 5, 6]), (30, [1, 5, 4, 7]), (11, [1, 4, 6, 7]), (13, [1, 7, 5, 6]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (13, [2, 3, 5, 6]), (13, [3, 5, 7, 2]), (3, [2, 3, 6, 7]), (13, [2, 4, 5, 6]), (13, [4, 5, 7, 2]), (3, [2, 4, 6, 7]), (12, [2, 5, 7, 6]), (3, [5, 3, 4, 6]), (11, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (3, [5, 3, 7, 6]), (3, [5, 4, 7, 6])]
theorem tagsOK397_4 : checkFootprintTags B397 4 tags397_4 = true := by decide +kernel
theorem labelsOK397_4 : checkTagLabels models4 tags397_4 = true := by decide +kernel

def tags397_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (1246, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 6, 1, 2, 5]), (3576, [0, 3, 7, 1, 5, 2]), (1246, [1, 2, 0, 3, 6, 7]), (3576, [0, 4, 6, 1, 2, 5]), (3576, [0, 4, 7, 1, 5, 2]), (1246, [1, 2, 0, 4, 6, 7]), (3448, [0, 6, 7, 1, 5, 2]), (1246, [1, 5, 0, 3, 4, 6]), (3294, [1, 5, 0, 3, 4, 7]), (1099, [1, 0, 3, 4, 6, 7]), (1246, [1, 5, 0, 3, 7, 6]), (1246, [1, 5, 0, 4, 7, 6]), (1246, [2, 5, 0, 3, 4, 6]), (1246, [5, 2, 0, 3, 4, 7]), (75, [2, 0, 3, 4, 6, 7]), (1182, [2, 5, 0, 3, 7, 6]), (1182, [2, 5, 0, 4, 7, 6]), (75, [5, 0, 3, 4, 7, 6]), (3576, [1, 2, 5, 3, 4, 6]), (3576, [1, 5, 2, 3, 4, 7]), (1246, [1, 2, 3, 4, 6, 7]), (3448, [1, 2, 5, 3, 7, 6]), (3448, [1, 2, 5, 4, 7, 6]), (1246, [1, 5, 3, 4, 7, 6]), (1182, [2, 5, 3, 4, 7, 6])]
theorem tagsOK397_6 : checkFootprintTags B397 6 tags397_6 = true := by decide +kernel
theorem labelsOK397_6 : checkTagLabels models6 tags397_6 = true := by decide +kernel


theorem score397_0 : Erdos23Certificate89H8.block0 B397 = (-60412853434001080320000000000000) := by decide +kernel


theorem score397_1 : fastTagged1 B397 tags397_4 + 0 = (5265177630424063262710944883200) := by decide +kernel


theorem score397_2 : Erdos23Certificate89H8.independentPairScore B397 + (tg3 B397 tags397_6 + 0) = (0) := by decide +kernel


theorem score397_3 : fastTagged4 B397 tags397_4 + 0 = (-528324242933957813694493148160) := by decide +kernel


theorem score397_4 : taggedBlock4 B397 tags397_6 = (25642659086649329072716545408000) := by decide +kernel


theorem score397_5 : Erdos23Certificate89H8.block5 B397 = (-2745217046919916800000000000000) := by decide +kernel


theorem score397_6 : taggedBlock6 B397 tags397_6 = (-14510389050246632241259782144000) := by decide +kernel


theorem score397_7 : taggedBlock7 B397 tags397_6 = (0) := by decide +kernel


theorem score397_8 : fastTagged15 B397 tags397_4 + 0 = (-14858680132683558882684386582400) := by decide +kernel


theorem score397_9 : taggedBlock9 B397 tags397_6 = (0) := by decide +kernel


theorem score397_10 : fastTagged21 B397 tags397_4 + 0 = (11209572795582377724440033418240) := by decide +kernel


theorem score397_11 : taggedBlock11 B397 tags397_6 = (38546087364006647040000000000000) := by decide +kernel


theorem score397_12 : taggedBlock12 B397 tags397_6 = (0) := by decide +kernel


theorem score397_13 : fastTagged29 B397 tags397_3 + 0 = (-1344719337990095848090251110400) := by decide +kernel


theorem score397_14 : fastTagged30 B397 tags397_4 + 0 = (0) := by decide +kernel


theorem score397_15 : fastTagged31 B397 tags397_4 + 0 = (18002169459012213642985015080960) := by decide +kernel


theorem score397_16 : taggedBlock16 B397 tags397_6 = (12513893178730648320000000000000) := by decide +kernel


theorem score397_17 : fastTagged37 B397 tags397_3 + 0 = (-13570829538204204398509888896000) := by decide +kernel


theorem score397_18 : taggedBlock18 B397 tags397_6 = (14679542850101029447516037376000) := by decide +kernel


theorem score397_19 : fastTagged43 B397 tags397_4 + 0 = (15451428145302334434965055943680) := by decide +kernel


theorem score397_20 : taggedBlock20 B397 tags397_6 = (-24315215586676439040000000000000) := by decide +kernel


theorem score397_21 : fastTagged48 B397 tags397_3 + 0 = (2357859656449918927295607340800) := by decide +kernel


theorem score397_22 : fastTagged49 B397 tags397_2 + 0 = (-2269750878725611730564763648000) := by decide +kernel


theorem score397_23 : taggedBlock23 B397 tags397_6 = (0) := by decide +kernel


theorem score397_24 : fastTagged51 B397 tags397_2 + 0 = (-290105831357209809402026227200) := by decide +kernel


theorem score397_25 : Erdos23Certificate89H8.block25 B397 = (-14434711626817988352000000000000) := by decide +kernel


theorem score397_26 : taggedBlock26 B397 tags397_6 = (503847404976706560000000000000) := by decide +kernel


theorem score397_27 : Erdos23Certificate89H8.compressedBlock27 B397 = (184961224097052480000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked397 : score (Erdos23Enumeration.matrix 8 0x44365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B397 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B397 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B397 x y = Erdos23Certificate89H8Core.B397 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B397 symmetric Erdos23Certificate89H8Core.tags397_2  Erdos23Certificate89H8Core.tags397_3  Erdos23Certificate89H8Core.tags397_4  Erdos23Certificate89H8Core.tags397_6
    Erdos23Certificate89H8Core.tagsOK397_2 Erdos23Certificate89H8Core.labelsOK397_2 Erdos23Certificate89H8Core.tagsOK397_3 Erdos23Certificate89H8Core.labelsOK397_3 Erdos23Certificate89H8Core.tagsOK397_4 Erdos23Certificate89H8Core.labelsOK397_4 Erdos23Certificate89H8Core.tagsOK397_6 Erdos23Certificate89H8Core.labelsOK397_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score397_0, Erdos23Certificate89H8Core.score397_1, Erdos23Certificate89H8Core.score397_2, Erdos23Certificate89H8Core.score397_3, Erdos23Certificate89H8Core.score397_4, Erdos23Certificate89H8Core.score397_5, Erdos23Certificate89H8Core.score397_6, Erdos23Certificate89H8Core.score397_7, Erdos23Certificate89H8Core.score397_8, Erdos23Certificate89H8Core.score397_9, Erdos23Certificate89H8Core.score397_10, Erdos23Certificate89H8Core.score397_11, Erdos23Certificate89H8Core.score397_12, Erdos23Certificate89H8Core.score397_13, Erdos23Certificate89H8Core.score397_14, Erdos23Certificate89H8Core.score397_15, Erdos23Certificate89H8Core.score397_16, Erdos23Certificate89H8Core.score397_17, Erdos23Certificate89H8Core.score397_18, Erdos23Certificate89H8Core.score397_19, Erdos23Certificate89H8Core.score397_20, Erdos23Certificate89H8Core.score397_21, Erdos23Certificate89H8Core.score397_22, Erdos23Certificate89H8Core.score397_23, Erdos23Certificate89H8Core.score397_24, Erdos23Certificate89H8Core.score397_25, Erdos23Certificate89H8Core.score397_26, Erdos23Certificate89H8Core.score397_27]
  decide +kernel

end Erdos23Certificate89H8
