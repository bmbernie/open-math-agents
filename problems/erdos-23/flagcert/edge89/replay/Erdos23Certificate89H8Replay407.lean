import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B407 : Matrix 8 := fromRows 8 #[230, 25, 25, 230, 230, 25, 25, 25]

def tags407_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (1, [3, 7]), (1, [4, 5]), (1, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK407_2 : checkFootprintTags B407 2 tags407_2 = true := by decide +kernel
theorem labelsOK407_2 : checkTagLabels models2 tags407_2 = true := by decide +kernel

def tags407_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (3, [6, 0, 3]), (3, [7, 0, 3]), (3, [5, 0, 4]), (3, [6, 0, 4]), (3, [7, 0, 4]), (3, [0, 5, 6]), (3, [0, 5, 7]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (3, [3, 1, 7]), (3, [4, 1, 5]), (3, [4, 1, 6]), (3, [4, 1, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [3, 2, 6]), (3, [3, 2, 7]), (3, [4, 2, 5]), (3, [4, 2, 6]), (3, [4, 2, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (3, [6, 3, 4]), (3, [7, 3, 4]), (3, [3, 5, 6]), (3, [3, 5, 7]), (3, [3, 6, 7]), (3, [4, 5, 6]), (3, [4, 5, 7]), (3, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK407_3 : checkFootprintTags B407 3 tags407_3 = true := by decide +kernel
theorem labelsOK407_3 : checkTagLabels models3 tags407_3 = true := by decide +kernel

def tags407_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (30, [0, 3, 1, 6]), (30, [0, 3, 1, 7]), (30, [0, 4, 1, 5]), (30, [0, 4, 1, 6]), (30, [0, 4, 1, 7]), (11, [0, 1, 5, 6]), (11, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (30, [0, 3, 2, 6]), (30, [0, 3, 2, 7]), (30, [0, 4, 2, 5]), (30, [0, 4, 2, 6]), (30, [0, 4, 2, 7]), (11, [0, 2, 5, 6]), (11, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (11, [6, 0, 3, 4]), (11, [7, 0, 3, 4]), (30, [0, 3, 5, 6]), (30, [0, 3, 5, 7]), (30, [0, 3, 6, 7]), (30, [0, 4, 5, 6]), (30, [0, 4, 5, 7]), (30, [0, 4, 6, 7]), (11, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (11, [3, 1, 2, 6]), (11, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (30, [1, 5, 3, 4]), (30, [1, 6, 3, 4]), (30, [1, 7, 3, 4]), (11, [3, 1, 5, 6]), (11, [3, 1, 5, 7]), (11, [3, 1, 6, 7]), (11, [4, 1, 5, 6]), (11, [4, 1, 5, 7]), (11, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (30, [2, 5, 3, 4]), (30, [2, 6, 3, 4]), (30, [2, 7, 3, 4]), (11, [3, 2, 5, 6]), (11, [3, 2, 5, 7]), (11, [3, 2, 6, 7]), (11, [4, 2, 5, 6]), (11, [4, 2, 5, 7]), (11, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (30, [3, 4, 5, 6]), (30, [3, 4, 5, 7]), (30, [3, 4, 6, 7]), (11, [3, 5, 6, 7]), (11, [4, 5, 6, 7])]
theorem tagsOK407_4 : checkFootprintTags B407 4 tags407_4 = true := by decide +kernel
theorem labelsOK407_4 : checkTagLabels models4 tags407_4 = true := by decide +kernel

def tags407_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (7672, [0, 3, 4, 1, 2, 6]), (7672, [0, 3, 4, 1, 2, 7]), (3294, [0, 3, 1, 2, 5, 6]), (3294, [0, 3, 1, 2, 5, 7]), (3294, [0, 3, 1, 2, 6, 7]), (3294, [0, 4, 1, 2, 5, 6]), (3294, [0, 4, 1, 2, 5, 7]), (3294, [0, 4, 1, 2, 6, 7]), (1099, [0, 1, 2, 5, 6, 7]), (7672, [0, 3, 4, 1, 5, 6]), (7672, [0, 3, 4, 1, 5, 7]), (7672, [0, 3, 4, 1, 6, 7]), (3294, [0, 3, 1, 5, 6, 7]), (3294, [0, 4, 1, 5, 6, 7]), (7672, [0, 3, 4, 2, 5, 6]), (7672, [0, 3, 4, 2, 5, 7]), (7672, [0, 3, 4, 2, 6, 7]), (3294, [0, 3, 2, 5, 6, 7]), (3294, [0, 4, 2, 5, 6, 7]), (7672, [0, 3, 4, 5, 6, 7]), (3294, [3, 4, 1, 2, 5, 6]), (3294, [3, 4, 1, 2, 5, 7]), (3294, [3, 4, 1, 2, 6, 7]), (1099, [3, 1, 2, 5, 6, 7]), (1099, [4, 1, 2, 5, 6, 7]), (3294, [3, 4, 1, 5, 6, 7]), (3294, [3, 4, 2, 5, 6, 7])]
theorem tagsOK407_6 : checkFootprintTags B407 6 tags407_6 = true := by decide +kernel
theorem labelsOK407_6 : checkTagLabels models6 tags407_6 = true := by decide +kernel


theorem score407_0 : Erdos23Certificate89H8.block0 B407 = (-86156967113262904320000000000000) := by decide +kernel


theorem score407_1 : fastTagged1 B407 tags407_4 + 0 = (0) := by decide +kernel


theorem score407_2 : Erdos23Certificate89H8.independentPairScore B407 + (tg3 B407 tags407_6 + 0) = (0) := by decide +kernel


theorem score407_3 : fastTagged4 B407 tags407_4 + 0 = (5846009449725830306265886080000) := by decide +kernel


theorem score407_4 : taggedBlock4 B407 tags407_6 = (0) := by decide +kernel


theorem score407_5 : Erdos23Certificate89H8.block5 B407 = (-16726043397269606400000000000000) := by decide +kernel


theorem score407_6 : taggedBlock6 B407 tags407_6 = (0) := by decide +kernel


theorem score407_7 : taggedBlock7 B407 tags407_6 = (0) := by decide +kernel


theorem score407_8 : fastTagged15 B407 tags407_4 + 0 = (9584795136672118032666087168000) := by decide +kernel


theorem score407_9 : taggedBlock9 B407 tags407_6 = (0) := by decide +kernel


theorem score407_10 : fastTagged21 B407 tags407_4 + 0 = (0) := by decide +kernel


theorem score407_11 : taggedBlock11 B407 tags407_6 = (0) := by decide +kernel


theorem score407_12 : taggedBlock12 B407 tags407_6 = (0) := by decide +kernel


theorem score407_13 : fastTagged29 B407 tags407_3 + 0 = (0) := by decide +kernel


theorem score407_14 : fastTagged30 B407 tags407_4 + 0 = (0) := by decide +kernel


theorem score407_15 : fastTagged31 B407 tags407_4 + 0 = (172331770114213317725053908787200) := by decide +kernel


theorem score407_16 : taggedBlock16 B407 tags407_6 = (0) := by decide +kernel


theorem score407_17 : fastTagged37 B407 tags407_3 + 0 = (0) := by decide +kernel


theorem score407_18 : taggedBlock18 B407 tags407_6 = (63027232855278455735750338560000) := by decide +kernel


theorem score407_19 : fastTagged43 B407 tags407_4 + 0 = (0) := by decide +kernel


theorem score407_20 : taggedBlock20 B407 tags407_6 = (-191832386342849683200000000000000) := by decide +kernel


theorem score407_21 : fastTagged48 B407 tags407_3 + 0 = (9416076798008248076511167904000) := by decide +kernel


theorem score407_22 : fastTagged49 B407 tags407_2 + 0 = (0) := by decide +kernel


theorem score407_23 : taggedBlock23 B407 tags407_6 = (0) := by decide +kernel


theorem score407_24 : fastTagged51 B407 tags407_2 + 0 = (-3525585473283594849402120000000) := by decide +kernel


theorem score407_25 : Erdos23Certificate89H8.block25 B407 = (40907549246232049920000000000000) := by decide +kernel


theorem score407_26 : taggedBlock26 B407 tags407_6 = (-2078370545528914560000000000000) := by decide +kernel


theorem score407_27 : Erdos23Certificate89H8.compressedBlock27 B407 = (-871960056457533120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked407 : score (Erdos23Enumeration.matrix 8 0x32ce5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B407 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B407 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B407 x y = Erdos23Certificate89H8Core.B407 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B407 symmetric Erdos23Certificate89H8Core.tags407_2  Erdos23Certificate89H8Core.tags407_3  Erdos23Certificate89H8Core.tags407_4  Erdos23Certificate89H8Core.tags407_6
    Erdos23Certificate89H8Core.tagsOK407_2 Erdos23Certificate89H8Core.labelsOK407_2 Erdos23Certificate89H8Core.tagsOK407_3 Erdos23Certificate89H8Core.labelsOK407_3 Erdos23Certificate89H8Core.tagsOK407_4 Erdos23Certificate89H8Core.labelsOK407_4 Erdos23Certificate89H8Core.tagsOK407_6 Erdos23Certificate89H8Core.labelsOK407_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score407_0, Erdos23Certificate89H8Core.score407_1, Erdos23Certificate89H8Core.score407_2, Erdos23Certificate89H8Core.score407_3, Erdos23Certificate89H8Core.score407_4, Erdos23Certificate89H8Core.score407_5, Erdos23Certificate89H8Core.score407_6, Erdos23Certificate89H8Core.score407_7, Erdos23Certificate89H8Core.score407_8, Erdos23Certificate89H8Core.score407_9, Erdos23Certificate89H8Core.score407_10, Erdos23Certificate89H8Core.score407_11, Erdos23Certificate89H8Core.score407_12, Erdos23Certificate89H8Core.score407_13, Erdos23Certificate89H8Core.score407_14, Erdos23Certificate89H8Core.score407_15, Erdos23Certificate89H8Core.score407_16, Erdos23Certificate89H8Core.score407_17, Erdos23Certificate89H8Core.score407_18, Erdos23Certificate89H8Core.score407_19, Erdos23Certificate89H8Core.score407_20, Erdos23Certificate89H8Core.score407_21, Erdos23Certificate89H8Core.score407_22, Erdos23Certificate89H8Core.score407_23, Erdos23Certificate89H8Core.score407_24, Erdos23Certificate89H8Core.score407_25, Erdos23Certificate89H8Core.score407_26, Erdos23Certificate89H8Core.score407_27]
  decide +kernel

end Erdos23Certificate89H8
