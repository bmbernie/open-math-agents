import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B1 : Matrix 8 := fromRows 8 #[2, 1, 0, 0, 0, 0, 0, 0]

def tags1_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK1_2 : checkFootprintTags B1 2 tags1_2 = true := by decide +kernel
theorem labelsOK1_2 : checkTagLabels models2 tags1_2 = true := by decide +kernel

def tags1_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (0, [0, 2, 3]), (0, [0, 2, 4]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK1_3 : checkFootprintTags B1 3 tags1_3 = true := by decide +kernel
theorem labelsOK1_3 : checkTagLabels models3 tags1_3 = true := by decide +kernel

def tags1_4 : List (RootTag 8) := [(1, [0, 1, 2, 3]), (1, [0, 1, 2, 4]), (1, [0, 1, 2, 5]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (1, [0, 1, 3, 4]), (1, [0, 1, 3, 5]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (0, [0, 2, 3, 4]), (0, [0, 2, 3, 5]), (0, [0, 2, 3, 6]), (0, [0, 2, 3, 7]), (0, [0, 2, 4, 5]), (0, [0, 2, 4, 6]), (0, [0, 2, 4, 7]), (0, [0, 2, 5, 6]), (0, [0, 2, 5, 7]), (0, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK1_4 : checkFootprintTags B1 4 tags1_4 = true := by decide +kernel
theorem labelsOK1_4 : checkTagLabels models4 tags1_4 = true := by decide +kernel

def tags1_6 : List (RootTag 8) := [(1, [0, 1, 2, 3, 4, 5]), (1, [0, 1, 2, 3, 4, 6]), (1, [0, 1, 2, 3, 4, 7]), (1, [0, 1, 2, 3, 5, 6]), (1, [0, 1, 2, 3, 5, 7]), (1, [0, 1, 2, 3, 6, 7]), (1, [0, 1, 2, 4, 5, 6]), (1, [0, 1, 2, 4, 5, 7]), (1, [0, 1, 2, 4, 6, 7]), (1, [0, 1, 2, 5, 6, 7]), (1, [0, 1, 3, 4, 5, 6]), (1, [0, 1, 3, 4, 5, 7]), (1, [0, 1, 3, 4, 6, 7]), (1, [0, 1, 3, 5, 6, 7]), (1, [0, 1, 4, 5, 6, 7]), (0, [0, 2, 3, 4, 5, 6]), (0, [0, 2, 3, 4, 5, 7]), (0, [0, 2, 3, 4, 6, 7]), (0, [0, 2, 3, 5, 6, 7]), (0, [0, 2, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (0, [1, 2, 3, 4, 5, 6]), (0, [1, 2, 3, 4, 5, 7]), (0, [1, 2, 3, 4, 6, 7]), (0, [1, 2, 3, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK1_6 : checkFootprintTags B1 6 tags1_6 = true := by decide +kernel
theorem labelsOK1_6 : checkTagLabels models6 tags1_6 = true := by decide +kernel


theorem score1_0 : Erdos23Certificate89H8.block0 B1 = (94051828641569863680000000000000) := by decide +kernel


theorem score1_1 : fastTagged1 B1 tags1_4 + 0 = (0) := by decide +kernel


theorem score1_2 : Erdos23Certificate89H8.independentPairScore B1 + (tg3 B1 tags1_6 + 0) = (-116465642453221205760000000000000) := by decide +kernel


theorem score1_3 : fastTagged4 B1 tags1_4 + 0 = (235640069516768050134550776441600) := by decide +kernel


theorem score1_4 : taggedBlock4 B1 tags1_6 = (0) := by decide +kernel


theorem score1_5 : Erdos23Certificate89H8.block5 B1 = (0) := by decide +kernel


theorem score1_6 : taggedBlock6 B1 tags1_6 = (0) := by decide +kernel


theorem score1_7 : taggedBlock7 B1 tags1_6 = (0) := by decide +kernel


theorem score1_8 : fastTagged15 B1 tags1_4 + 0 = (0) := by decide +kernel


theorem score1_9 : taggedBlock9 B1 tags1_6 = (0) := by decide +kernel


theorem score1_10 : fastTagged21 B1 tags1_4 + 0 = (0) := by decide +kernel


theorem score1_11 : taggedBlock11 B1 tags1_6 = (-574775196880225017600000000000000) := by decide +kernel


theorem score1_12 : taggedBlock12 B1 tags1_6 = (0) := by decide +kernel


theorem score1_13 : fastTagged29 B1 tags1_3 + 0 = (0) := by decide +kernel


theorem score1_14 : fastTagged30 B1 tags1_4 + 0 = (300122602043314056160494928896000) := by decide +kernel


theorem score1_15 : fastTagged31 B1 tags1_4 + 0 = (0) := by decide +kernel


theorem score1_16 : taggedBlock16 B1 tags1_6 = (0) := by decide +kernel


theorem score1_17 : fastTagged37 B1 tags1_3 + 0 = (37980741257196888054130934400000) := by decide +kernel


theorem score1_18 : taggedBlock18 B1 tags1_6 = (0) := by decide +kernel


theorem score1_19 : fastTagged43 B1 tags1_4 + 0 = (0) := by decide +kernel


theorem score1_20 : taggedBlock20 B1 tags1_6 = (0) := by decide +kernel


theorem score1_21 : fastTagged48 B1 tags1_3 + 0 = (-3898538654074762369623291648000) := by decide +kernel


theorem score1_22 : quadFast49 B1 tags1_2 + 0 = (761057938107748394696056320000) := by decide +kernel


theorem score1_23 : taggedBlock23 B1 tags1_6 = (0) := by decide +kernel


theorem score1_24 : fastTagged51 B1 tags1_2 + 0 = (0) := by decide +kernel


theorem score1_25 : Erdos23Certificate89H8.block25 B1 = (-181518423352670638080000000000000) := by decide +kernel


theorem score1_26 : taggedBlock26 B1 tags1_6 = (0) := by decide +kernel


theorem score1_27 : Erdos23Certificate89H8.compressedBlock27 B1 = (208002108013142446080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked1 : score (Erdos23Enumeration.matrix 8 0x1) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B1 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B1 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B1 x y = Erdos23Certificate89H8Core.B1 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B1 symmetric Erdos23Certificate89H8Core.tags1_2  Erdos23Certificate89H8Core.tags1_3  Erdos23Certificate89H8Core.tags1_4  Erdos23Certificate89H8Core.tags1_6
    Erdos23Certificate89H8Core.tagsOK1_2 Erdos23Certificate89H8Core.labelsOK1_2 Erdos23Certificate89H8Core.tagsOK1_3 Erdos23Certificate89H8Core.labelsOK1_3 Erdos23Certificate89H8Core.tagsOK1_4 Erdos23Certificate89H8Core.labelsOK1_4 Erdos23Certificate89H8Core.tagsOK1_6 Erdos23Certificate89H8Core.labelsOK1_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score1_0, Erdos23Certificate89H8Core.score1_1, Erdos23Certificate89H8Core.score1_2, Erdos23Certificate89H8Core.score1_3, Erdos23Certificate89H8Core.score1_4, Erdos23Certificate89H8Core.score1_5, Erdos23Certificate89H8Core.score1_6, Erdos23Certificate89H8Core.score1_7, Erdos23Certificate89H8Core.score1_8, Erdos23Certificate89H8Core.score1_9, Erdos23Certificate89H8Core.score1_10, Erdos23Certificate89H8Core.score1_11, Erdos23Certificate89H8Core.score1_12, Erdos23Certificate89H8Core.score1_13, Erdos23Certificate89H8Core.score1_14, Erdos23Certificate89H8Core.score1_15, Erdos23Certificate89H8Core.score1_16, Erdos23Certificate89H8Core.score1_17, Erdos23Certificate89H8Core.score1_18, Erdos23Certificate89H8Core.score1_19, Erdos23Certificate89H8Core.score1_20, Erdos23Certificate89H8Core.score1_21, Erdos23Certificate89H8Core.score1_22, Erdos23Certificate89H8Core.score1_23, Erdos23Certificate89H8Core.score1_24, Erdos23Certificate89H8Core.score1_25, Erdos23Certificate89H8Core.score1_26, Erdos23Certificate89H8Core.score1_27]
  decide +kernel

end Erdos23Certificate89H8

