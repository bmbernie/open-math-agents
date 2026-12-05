import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B100 : Matrix 8 := fromRows 8 #[6, 137, 81, 98, 164, 24, 12, 18]

def tags100_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK100_2 : checkFootprintTags B100 2 tags100_2 = true := by decide +kernel
theorem labelsOK100_2 : checkTagLabels models2 tags100_2 = true := by decide +kernel

def tags100_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [3, 6, 0]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (1, [4, 7, 0]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [2, 6, 1]), (1, [1, 7, 2]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (3, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (3, [7, 1, 4]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (1, [2, 4, 3]), (1, [3, 5, 2]), (3, [6, 2, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (3, [4, 2, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (1, [3, 6, 4]), (1, [4, 7, 3]), (3, [3, 5, 6]), (1, [3, 5, 7]), (1, [3, 6, 7]), (1, [4, 5, 6]), (3, [4, 5, 7]), (1, [4, 7, 6]), (0, [5, 6, 7])]
theorem tagsOK100_3 : checkFootprintTags B100 3 tags100_3 = true := by decide +kernel
theorem labelsOK100_3 : checkTagLabels models3 tags100_3 = true := by decide +kernel

def tags100_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (13, [0, 2, 6, 1]), (13, [0, 1, 7, 2]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (13, [1, 3, 6, 0]), (11, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (13, [1, 7, 4, 0]), (1, [0, 1, 5, 6]), (3, [1, 0, 7, 5]), (3, [1, 0, 7, 6]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (13, [2, 6, 3, 0]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (13, [2, 4, 7, 0]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (1, [3, 6, 0, 4]), (1, [4, 7, 0, 3]), (3, [3, 5, 6, 0]), (1, [3, 5, 0, 7]), (1, [3, 6, 0, 7]), (1, [4, 5, 0, 6]), (3, [4, 5, 7, 0]), (1, [4, 7, 0, 6]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [3, 6, 2, 1]), (3, [1, 3, 7, 2]), (3, [4, 2, 5, 1]), (3, [2, 4, 6, 1]), (13, [4, 7, 1, 2]), (1, [2, 6, 1, 5]), (1, [1, 7, 2, 5]), (12, [1, 2, 6, 7]), (13, [3, 5, 4, 1]), (3, [3, 1, 6, 4]), (13, [1, 7, 4, 3]), (11, [3, 1, 5, 6]), (13, [1, 3, 5, 7]), (13, [1, 3, 6, 7]), (1, [4, 5, 1, 6]), (13, [4, 7, 1, 5]), (3, [7, 1, 4, 6]), (1, [1, 7, 5, 6]), (13, [4, 5, 3, 2]), (13, [2, 6, 3, 4]), (3, [4, 2, 7, 3]), (13, [3, 6, 2, 5]), (1, [3, 5, 2, 7]), (3, [6, 2, 3, 7]), (13, [2, 4, 5, 6]), (11, [4, 2, 5, 7]), (13, [2, 4, 7, 6]), (1, [2, 6, 5, 7]), (13, [3, 5, 4, 6]), (13, [4, 5, 3, 7]), (12, [3, 4, 7, 6]), (3, [3, 5, 6, 7]), (3, [4, 5, 7, 6])]
theorem tagsOK100_4 : checkFootprintTags B100 4 tags100_4 = true := by decide +kernel
theorem labelsOK100_4 : checkTagLabels models4 tags100_4 = true := by decide +kernel

def tags100_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1260, [2, 1, 3, 6, 0, 4]), (1260, [1, 2, 4, 7, 0, 3]), (1260, [3, 0, 2, 6, 1, 5]), (1187, [1, 0, 3, 5, 2, 7]), (1260, [1, 2, 6, 3, 0, 7]), (1187, [2, 0, 4, 5, 1, 6]), (1260, [4, 0, 1, 7, 2, 5]), (1260, [2, 1, 7, 4, 0, 6]), (86, [1, 2, 0, 6, 7, 5]), (1187, [3, 1, 5, 4, 0, 6]), (1260, [1, 4, 5, 3, 7, 0]), (1187, [1, 3, 7, 4, 6, 0]), (1109, [1, 3, 5, 6, 0, 7]), (86, [1, 4, 7, 5, 0, 6]), (1260, [2, 3, 5, 4, 6, 0]), (1187, [4, 2, 5, 3, 0, 7]), (1187, [2, 4, 6, 3, 7, 0]), (86, [2, 3, 6, 5, 0, 7]), (1109, [2, 4, 5, 7, 0, 6]), (86, [3, 4, 5, 7, 6, 0]), (1260, [3, 2, 4, 5, 6, 1]), (1260, [4, 1, 3, 5, 7, 2]), (3440, [1, 4, 6, 2, 3, 7]), (1187, [3, 1, 6, 2, 7, 5]), (1187, [4, 2, 7, 1, 6, 5]), (1260, [3, 4, 7, 1, 5, 6]), (1260, [4, 3, 6, 2, 5, 7])]
theorem tagsOK100_6 : checkFootprintTags B100 6 tags100_6 = true := by decide +kernel
theorem labelsOK100_6 : checkTagLabels models6 tags100_6 = true := by decide +kernel


theorem score100_0 : Erdos23Certificate89H8.block0 B100 = (-21796682915108344320000000000000) := by decide +kernel


theorem score100_1 : fastTagged1 B100 tags100_4 + 0 = (11522108930843313923362006786560) := by decide +kernel


theorem score100_2 : Erdos23Certificate89H8.independentPairScore B100 + (tg3 B100 tags100_6 + 0) = (0) := by decide +kernel


theorem score100_3 : fastTagged4 B100 tags100_4 + 0 = (338529994927882382966880591360) := by decide +kernel


theorem score100_4 : taggedBlock4 B100 tags100_6 = (0) := by decide +kernel


theorem score100_5 : Erdos23Certificate89H8.block5 B100 = (0) := by decide +kernel


theorem score100_6 : taggedBlock6 B100 tags100_6 = (0) := by decide +kernel


theorem score100_7 : taggedBlock7 B100 tags100_6 = (-10692929484308989102506330240000) := by decide +kernel


theorem score100_8 : fastTagged15 B100 tags100_4 + 0 = (0) := by decide +kernel


theorem score100_9 : taggedBlock9 B100 tags100_6 = (88079499487751143680000000000000) := by decide +kernel


theorem score100_10 : fastTagged21 B100 tags100_4 + 0 = (-6061515001066901410632209525760) := by decide +kernel


theorem score100_11 : taggedBlock11 B100 tags100_6 = (0) := by decide +kernel


theorem score100_12 : taggedBlock12 B100 tags100_6 = (0) := by decide +kernel


theorem score100_13 : fastTagged29 B100 tags100_3 + 0 = (-7394389740603865472196278016000) := by decide +kernel


theorem score100_14 : fastTagged30 B100 tags100_4 + 0 = (-17691291614908678011438748262400) := by decide +kernel


theorem score100_15 : fastTagged31 B100 tags100_4 + 0 = (13170775704541482809584990387200) := by decide +kernel


theorem score100_16 : taggedBlock16 B100 tags100_6 = (0) := by decide +kernel


theorem score100_17 : fastTagged37 B100 tags100_3 + 0 = (6901116669510817230695540044800) := by decide +kernel


theorem score100_18 : taggedBlock18 B100 tags100_6 = (-11505024446584838400000000000000) := by decide +kernel


theorem score100_19 : fastTagged43 B100 tags100_4 + 0 = (-5672335906846835780582680565760) := by decide +kernel


theorem score100_20 : taggedBlock20 B100 tags100_6 = (0) := by decide +kernel


theorem score100_21 : fastTagged48 B100 tags100_3 + 0 = (-7015349463853707669049588492800) := by decide +kernel


theorem score100_22 : quadFast49 B100 tags100_2 + 0 = (2332454560505612110925280000000) := by decide +kernel


theorem score100_23 : taggedBlock23 B100 tags100_6 = (0) := by decide +kernel


theorem score100_24 : fastTagged51 B100 tags100_2 + 0 = (-328867369144267334111766604800) := by decide +kernel


theorem score100_25 : Erdos23Certificate89H8.block25 B100 = (-12961134055589981184000000000000) := by decide +kernel


theorem score100_26 : taggedBlock26 B100 tags100_6 = (0) := by decide +kernel


theorem score100_27 : Erdos23Certificate89H8.compressedBlock27 B100 = (-21349222906106430720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked100 : score (Erdos23Enumeration.matrix 8 0x2466113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B100 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B100 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B100 x y = Erdos23Certificate89H8Core.B100 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B100 symmetric Erdos23Certificate89H8Core.tags100_2  Erdos23Certificate89H8Core.tags100_3  Erdos23Certificate89H8Core.tags100_4  Erdos23Certificate89H8Core.tags100_6
    Erdos23Certificate89H8Core.tagsOK100_2 Erdos23Certificate89H8Core.labelsOK100_2 Erdos23Certificate89H8Core.tagsOK100_3 Erdos23Certificate89H8Core.labelsOK100_3 Erdos23Certificate89H8Core.tagsOK100_4 Erdos23Certificate89H8Core.labelsOK100_4 Erdos23Certificate89H8Core.tagsOK100_6 Erdos23Certificate89H8Core.labelsOK100_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score100_0, Erdos23Certificate89H8Core.score100_1, Erdos23Certificate89H8Core.score100_2, Erdos23Certificate89H8Core.score100_3, Erdos23Certificate89H8Core.score100_4, Erdos23Certificate89H8Core.score100_5, Erdos23Certificate89H8Core.score100_6, Erdos23Certificate89H8Core.score100_7, Erdos23Certificate89H8Core.score100_8, Erdos23Certificate89H8Core.score100_9, Erdos23Certificate89H8Core.score100_10, Erdos23Certificate89H8Core.score100_11, Erdos23Certificate89H8Core.score100_12, Erdos23Certificate89H8Core.score100_13, Erdos23Certificate89H8Core.score100_14, Erdos23Certificate89H8Core.score100_15, Erdos23Certificate89H8Core.score100_16, Erdos23Certificate89H8Core.score100_17, Erdos23Certificate89H8Core.score100_18, Erdos23Certificate89H8Core.score100_19, Erdos23Certificate89H8Core.score100_20, Erdos23Certificate89H8Core.score100_21, Erdos23Certificate89H8Core.score100_22, Erdos23Certificate89H8Core.score100_23, Erdos23Certificate89H8Core.score100_24, Erdos23Certificate89H8Core.score100_25, Erdos23Certificate89H8Core.score100_26, Erdos23Certificate89H8Core.score100_27]
  decide +kernel

end Erdos23Certificate89H8

