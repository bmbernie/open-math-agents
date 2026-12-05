import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B155 : Matrix 8 := fromRows 8 #[6, 105, 177, 18, 12, 6, 2, 4]

def tags155_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK155_2 : checkFootprintTags B155 2 tags155_2 = true := by decide +kernel
theorem labelsOK155_2 : checkTagLabels models2 tags155_2 = true := by decide +kernel

def tags155_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (1, [1, 6, 2]), (1, [2, 7, 1]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (1, [2, 7, 3]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [2, 4, 7]), (1, [2, 5, 6]), (3, [2, 5, 7]), (1, [2, 7, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK155_3 : checkFootprintTags B155 3 tags155_3 = true := by decide +kernel
theorem labelsOK155_3 : checkTagLabels models3 tags155_3 = true := by decide +kernel

def tags155_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (1, [0, 2, 3, 6]), (3, [2, 0, 7, 3]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (11, [2, 0, 5, 7]), (3, [2, 0, 7, 6]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (3, [1, 3, 6, 2]), (12, [1, 2, 7, 3]), (13, [2, 5, 1, 4]), (12, [1, 2, 4, 6]), (3, [2, 4, 7, 1]), (13, [1, 5, 2, 6]), (13, [2, 5, 1, 7]), (12, [1, 2, 7, 6]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (3, [1, 5, 6, 4]), (1, [1, 5, 4, 7]), (1, [1, 6, 4, 7]), (3, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (13, [2, 4, 3, 7]), (1, [2, 5, 3, 6]), (3, [2, 5, 7, 3]), (1, [2, 7, 3, 6]), (3, [2, 4, 5, 6]), (11, [2, 4, 5, 7]), (3, [2, 4, 7, 6]), (3, [2, 5, 7, 6]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK155_4 : checkFootprintTags B155 4 tags155_4 = true := by decide +kernel
theorem labelsOK155_4 : checkTagLabels models4 tags155_4 = true := by decide +kernel

def tags155_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [1, 2, 4, 3, 0, 6]), (1260, [2, 1, 3, 4, 0, 7]), (1118, [1, 2, 0, 5, 3, 6]), (1182, [1, 2, 0, 5, 7, 3]), (1110, [1, 2, 0, 7, 3, 6]), (1182, [1, 2, 0, 5, 4, 6]), (1118, [2, 1, 0, 5, 4, 7]), (1110, [2, 1, 0, 6, 4, 7]), (1182, [1, 2, 0, 5, 7, 6]), (1101, [1, 3, 4, 0, 5, 6]), (77, [1, 3, 4, 0, 5, 7]), (77, [1, 3, 4, 0, 6, 7]), (75, [1, 0, 3, 5, 6, 7]), (11, [1, 0, 5, 6, 4, 7]), (77, [2, 4, 3, 0, 5, 6]), (1101, [2, 4, 3, 0, 5, 7]), (77, [2, 4, 3, 0, 7, 6]), (11, [2, 0, 5, 7, 3, 6]), (75, [2, 0, 4, 5, 7, 6]), (1, [3, 4, 0, 5, 6, 7]), (1260, [1, 2, 4, 3, 5, 6]), (1260, [2, 1, 3, 4, 5, 7]), (1196, [1, 2, 4, 3, 7, 6]), (1110, [1, 2, 5, 7, 3, 6]), (1110, [2, 1, 5, 6, 4, 7]), (77, [1, 3, 4, 5, 6, 7]), (77, [2, 4, 3, 5, 7, 6])]
theorem tagsOK155_6 : checkFootprintTags B155 6 tags155_6 = true := by decide +kernel
theorem labelsOK155_6 : checkTagLabels models6 tags155_6 = true := by decide +kernel


theorem score155_0 : Erdos23Certificate89H8.block0 B155 = (-8924626075477432320000000000000) := by decide +kernel


theorem score155_1 : fastTagged1 B155 tags155_4 + 0 = (-292398600755513490139752681600) := by decide +kernel


theorem score155_2 : Erdos23Certificate89H8.independentPairScore B155 + (tg3 B155 tags155_6 + 0) = (0) := by decide +kernel


theorem score155_3 : fastTagged4 B155 tags155_4 + 0 = (-2758494863363947098882242357760) := by decide +kernel


theorem score155_4 : taggedBlock4 B155 tags155_6 = (0) := by decide +kernel


theorem score155_5 : Erdos23Certificate89H8.block5 B155 = (713157731881056000000000000000) := by decide +kernel


theorem score155_6 : taggedBlock6 B155 tags155_6 = (-6712487096124902400000000000000) := by decide +kernel


theorem score155_7 : taggedBlock7 B155 tags155_6 = (0) := by decide +kernel


theorem score155_8 : fastTagged15 B155 tags155_4 + 0 = (6564011609023747037442649175040) := by decide +kernel


theorem score155_9 : taggedBlock9 B155 tags155_6 = (0) := by decide +kernel


theorem score155_10 : fastTagged21 B155 tags155_4 + 0 = (13605816954271778672181021239040) := by decide +kernel


theorem score155_11 : taggedBlock11 B155 tags155_6 = (-23168684912102231040000000000000) := by decide +kernel


theorem score155_12 : taggedBlock12 B155 tags155_6 = (760800993209758620268756992000) := by decide +kernel


theorem score155_13 : memoGram29 B155 tags155_3 + 0 = (-23689812304164764109636345600) := by decide +kernel


theorem score155_14 : fastTagged30 B155 tags155_4 + 0 = (9364521559799976407380943769600) := by decide +kernel


theorem score155_15 : fastTagged31 B155 tags155_4 + 0 = (5689032798347321904154756346880) := by decide +kernel


theorem score155_16 : taggedBlock16 B155 tags155_6 = (-1063984379078839680000000000000) := by decide +kernel


theorem score155_17 : memoGram37 B155 tags155_3 + 0 = (-24017286234152868379389565113600) := by decide +kernel


theorem score155_18 : taggedBlock18 B155 tags155_6 = (-40602300128154072000000000000000) := by decide +kernel


theorem score155_19 : fastTagged43 B155 tags155_4 + 0 = (5138235483148471660999364044800) := by decide +kernel


theorem score155_20 : taggedBlock20 B155 tags155_6 = (40689669287323203840000000000000) := by decide +kernel


theorem score155_21 : memoGram48 B155 tags155_3 + 0 = (7553653633248278687993015616000) := by decide +kernel


theorem score155_22 : quadFast49 B155 tags155_2 + 0 = (4357706783577158312355833856000) := by decide +kernel


theorem score155_23 : taggedBlock23 B155 tags155_6 = (-1567362215178587520000000000000) := by decide +kernel


theorem score155_24 : memoGram51 B155 tags155_2 + 0 = (-770281607710075301569704729600) := by decide +kernel


theorem score155_25 : Erdos23Certificate89H8.block25 B155 = (10174133204768687616000000000000) := by decide +kernel


theorem score155_26 : taggedBlock26 B155 tags155_6 = (0) := by decide +kernel


theorem score155_27 : Erdos23Certificate89H8.compressedBlock27 B155 = (5176566430332675840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked155 : score (Erdos23Enumeration.matrix 8 0x811b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B155 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B155 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B155 x y = Erdos23Certificate89H8Core.B155 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B155 symmetric Erdos23Certificate89H8Core.tags155_2  Erdos23Certificate89H8Core.tags155_3  Erdos23Certificate89H8Core.tags155_4  Erdos23Certificate89H8Core.tags155_6
    Erdos23Certificate89H8Core.tagsOK155_2 Erdos23Certificate89H8Core.labelsOK155_2 Erdos23Certificate89H8Core.tagsOK155_3 Erdos23Certificate89H8Core.labelsOK155_3 Erdos23Certificate89H8Core.tagsOK155_4 Erdos23Certificate89H8Core.labelsOK155_4 Erdos23Certificate89H8Core.tagsOK155_6 Erdos23Certificate89H8Core.labelsOK155_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score155_0, Erdos23Certificate89H8Core.score155_1, Erdos23Certificate89H8Core.score155_2, Erdos23Certificate89H8Core.score155_3, Erdos23Certificate89H8Core.score155_4, Erdos23Certificate89H8Core.score155_5, Erdos23Certificate89H8Core.score155_6, Erdos23Certificate89H8Core.score155_7, Erdos23Certificate89H8Core.score155_8, Erdos23Certificate89H8Core.score155_9, Erdos23Certificate89H8Core.score155_10, Erdos23Certificate89H8Core.score155_11, Erdos23Certificate89H8Core.score155_12, Erdos23Certificate89H8Core.score155_13, Erdos23Certificate89H8Core.score155_14, Erdos23Certificate89H8Core.score155_15, Erdos23Certificate89H8Core.score155_16, Erdos23Certificate89H8Core.score155_17, Erdos23Certificate89H8Core.score155_18, Erdos23Certificate89H8Core.score155_19, Erdos23Certificate89H8Core.score155_20, Erdos23Certificate89H8Core.score155_21, Erdos23Certificate89H8Core.score155_22, Erdos23Certificate89H8Core.score155_23, Erdos23Certificate89H8Core.score155_24, Erdos23Certificate89H8Core.score155_25, Erdos23Certificate89H8Core.score155_26, Erdos23Certificate89H8Core.score155_27]
  decide +kernel

end Erdos23Certificate89H8

