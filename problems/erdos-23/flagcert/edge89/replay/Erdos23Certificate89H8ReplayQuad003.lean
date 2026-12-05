import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B3 : Matrix 8 := fromRows 8 #[2, 1, 8, 4, 32, 16, 0, 0]

def tags3_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK3_2 : checkFootprintTags B3 2 tags3_2 = true := by decide +kernel
theorem labelsOK3_2 : checkTagLabels models2 tags3_2 = true := by decide +kernel

def tags3_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (0, [0, 2, 4]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK3_3 : checkFootprintTags B3 3 tags3_3 = true := by decide +kernel
theorem labelsOK3_3 : checkTagLabels models3 tags3_3 = true := by decide +kernel

def tags3_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (1, [0, 1, 2, 4]), (1, [0, 1, 2, 5]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (1, [0, 1, 3, 4]), (1, [0, 1, 3, 5]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (1, [2, 3, 0, 4]), (1, [2, 3, 0, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (1, [4, 5, 0, 2]), (0, [0, 2, 4, 6]), (0, [0, 2, 4, 7]), (0, [0, 2, 5, 6]), (0, [0, 2, 5, 7]), (0, [0, 2, 6, 7]), (1, [4, 5, 0, 3]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (1, [4, 5, 1, 2]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (1, [4, 5, 1, 3]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (12, [2, 4, 5, 3]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (1, [4, 5, 2, 6]), (1, [4, 5, 2, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [4, 5, 3, 6]), (1, [4, 5, 3, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK3_4 : checkFootprintTags B3 4 tags3_4 = true := by decide +kernel
theorem labelsOK3_4 : checkTagLabels models4 tags3_4 = true := by decide +kernel

def tags3_6 : List (RootTag 8) := [(1184, [0, 2, 4, 5, 3, 1]), (12, [0, 2, 3, 1, 4, 6]), (12, [0, 2, 3, 1, 4, 7]), (12, [0, 2, 3, 1, 5, 6]), (12, [0, 2, 3, 1, 5, 7]), (12, [0, 2, 3, 1, 6, 7]), (12, [0, 4, 5, 1, 2, 6]), (12, [0, 4, 5, 1, 2, 7]), (1, [0, 1, 2, 4, 6, 7]), (1, [0, 1, 2, 5, 6, 7]), (12, [0, 4, 5, 1, 3, 6]), (12, [0, 4, 5, 1, 3, 7]), (1, [0, 1, 3, 4, 6, 7]), (1, [0, 1, 3, 5, 6, 7]), (12, [0, 4, 5, 1, 6, 7]), (12, [2, 4, 5, 3, 0, 6]), (12, [2, 4, 5, 3, 0, 7]), (1, [2, 3, 0, 4, 6, 7]), (1, [2, 3, 0, 5, 6, 7]), (1, [4, 5, 0, 2, 6, 7]), (1, [4, 5, 0, 3, 6, 7]), (12, [2, 4, 5, 3, 1, 6]), (12, [2, 4, 5, 3, 1, 7]), (1, [2, 3, 1, 4, 6, 7]), (1, [2, 3, 1, 5, 6, 7]), (1, [4, 5, 1, 2, 6, 7]), (1, [4, 5, 1, 3, 6, 7]), (12, [2, 4, 5, 3, 6, 7])]
theorem tagsOK3_6 : checkFootprintTags B3 6 tags3_6 = true := by decide +kernel
theorem labelsOK3_6 : checkTagLabels models6 tags3_6 = true := by decide +kernel


theorem score3_0 : Erdos23Certificate89H8.block0 B3 = (68307714962308039680000000000000) := by decide +kernel


theorem score3_1 : fastTagged1 B3 tags3_4 + 0 = (32335713870660065793506067498240) := by decide +kernel


theorem score3_2 : Erdos23Certificate89H8.independentPairScore B3 + (tg3 B3 tags3_6 + 0) = (-7181114325055059489652113408000) := by decide +kernel


theorem score3_3 : fastTagged4 B3 tags3_4 + 0 = (-9727855028768327840018780451840) := by decide +kernel


theorem score3_4 : taggedBlock4 B3 tags3_6 = (0) := by decide +kernel


theorem score3_5 : Erdos23Certificate89H8.block5 B3 = (0) := by decide +kernel


theorem score3_6 : taggedBlock6 B3 tags3_6 = (50799034568672632095545127744000) := by decide +kernel


theorem score3_7 : taggedBlock7 B3 tags3_6 = (0) := by decide +kernel


theorem score3_8 : fastTagged15 B3 tags3_4 + 0 = (0) := by decide +kernel


theorem score3_9 : taggedBlock9 B3 tags3_6 = (0) := by decide +kernel


theorem score3_10 : fastTagged21 B3 tags3_4 + 0 = (0) := by decide +kernel


theorem score3_11 : taggedBlock11 B3 tags3_6 = (-220871817008388564480000000000000) := by decide +kernel


theorem score3_12 : taggedBlock12 B3 tags3_6 = (0) := by decide +kernel


theorem score3_13 : fastTagged29 B3 tags3_3 + 0 = (0) := by decide +kernel


theorem score3_14 : fastTagged30 B3 tags3_4 + 0 = (123647073810573142236423941084160) := by decide +kernel


theorem score3_15 : fastTagged31 B3 tags3_4 + 0 = (0) := by decide +kernel


theorem score3_16 : taggedBlock16 B3 tags3_6 = (0) := by decide +kernel


theorem score3_17 : fastTagged37 B3 tags3_3 + 0 = (39111175989879617204137272038400) := by decide +kernel


theorem score3_18 : taggedBlock18 B3 tags3_6 = (0) := by decide +kernel


theorem score3_19 : fastTagged43 B3 tags3_4 + 0 = (0) := by decide +kernel


theorem score3_20 : taggedBlock20 B3 tags3_6 = (0) := by decide +kernel


theorem score3_21 : fastTagged48 B3 tags3_3 + 0 = (6661794055941138831564479385600) := by decide +kernel


theorem score3_22 : quadFast49 B3 tags3_2 + 0 = (-4414136041024940689237126656000) := by decide +kernel


theorem score3_23 : taggedBlock23 B3 tags3_6 = (0) := by decide +kernel


theorem score3_24 : fastTagged51 B3 tags3_2 + 0 = (0) := by decide +kernel


theorem score3_25 : Erdos23Certificate89H8.block25 B3 = (-122545174181649601536000000000000) := by decide +kernel


theorem score3_26 : taggedBlock26 B3 tags3_6 = (0) := by decide +kernel


theorem score3_27 : Erdos23Certificate89H8.compressedBlock27 B3 = (43756541014959843840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked3 : score (Erdos23Enumeration.matrix 8 0x4021) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B3 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B3 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B3 x y = Erdos23Certificate89H8Core.B3 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B3 symmetric Erdos23Certificate89H8Core.tags3_2  Erdos23Certificate89H8Core.tags3_3  Erdos23Certificate89H8Core.tags3_4  Erdos23Certificate89H8Core.tags3_6
    Erdos23Certificate89H8Core.tagsOK3_2 Erdos23Certificate89H8Core.labelsOK3_2 Erdos23Certificate89H8Core.tagsOK3_3 Erdos23Certificate89H8Core.labelsOK3_3 Erdos23Certificate89H8Core.tagsOK3_4 Erdos23Certificate89H8Core.labelsOK3_4 Erdos23Certificate89H8Core.tagsOK3_6 Erdos23Certificate89H8Core.labelsOK3_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score3_0, Erdos23Certificate89H8Core.score3_1, Erdos23Certificate89H8Core.score3_2, Erdos23Certificate89H8Core.score3_3, Erdos23Certificate89H8Core.score3_4, Erdos23Certificate89H8Core.score3_5, Erdos23Certificate89H8Core.score3_6, Erdos23Certificate89H8Core.score3_7, Erdos23Certificate89H8Core.score3_8, Erdos23Certificate89H8Core.score3_9, Erdos23Certificate89H8Core.score3_10, Erdos23Certificate89H8Core.score3_11, Erdos23Certificate89H8Core.score3_12, Erdos23Certificate89H8Core.score3_13, Erdos23Certificate89H8Core.score3_14, Erdos23Certificate89H8Core.score3_15, Erdos23Certificate89H8Core.score3_16, Erdos23Certificate89H8Core.score3_17, Erdos23Certificate89H8Core.score3_18, Erdos23Certificate89H8Core.score3_19, Erdos23Certificate89H8Core.score3_20, Erdos23Certificate89H8Core.score3_21, Erdos23Certificate89H8Core.score3_22, Erdos23Certificate89H8Core.score3_23, Erdos23Certificate89H8Core.score3_24, Erdos23Certificate89H8Core.score3_25, Erdos23Certificate89H8Core.score3_26, Erdos23Certificate89H8Core.score3_27]
  decide +kernel

end Erdos23Certificate89H8

