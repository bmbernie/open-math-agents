import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B83 : Matrix 8 := fromRows 8 #[6, 9, 17, 34, 36, 24, 128, 64]

def tags83_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK83_2 : checkFootprintTags B83 2 tags83_2 = true := by decide +kernel
theorem labelsOK83_2 : checkTagLabels models2 tags83_2 = true := by decide +kernel

def tags83_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (1, [6, 7, 0]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (1, [6, 7, 1]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK83_3 : checkFootprintTags B83 3 tags83_3 = true := by decide +kernel
theorem labelsOK83_3 : checkTagLabels models3 tags83_3 = true := by decide +kernel

def tags83_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (12, [0, 6, 7, 1]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (12, [0, 6, 7, 2]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [3, 5, 0, 6]), (1, [3, 5, 0, 7]), (1, [6, 7, 0, 3]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (1, [6, 7, 0, 4]), (1, [6, 7, 0, 5]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (13, [3, 5, 4, 1]), (1, [1, 3, 4, 6]), (1, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (12, [1, 6, 7, 3]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (1, [6, 7, 1, 4]), (1, [6, 7, 1, 5]), (13, [4, 5, 3, 2]), (1, [2, 4, 3, 6]), (1, [2, 4, 3, 7]), (1, [3, 5, 2, 6]), (1, [3, 5, 2, 7]), (1, [6, 7, 2, 3]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (12, [2, 6, 7, 4]), (1, [6, 7, 2, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (12, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK83_4 : checkFootprintTags B83 4 tags83_4 = true := by decide +kernel
theorem labelsOK83_4 : checkTagLabels models4 tags83_4 = true := by decide +kernel

def tags83_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (86, [1, 2, 0, 4, 3, 6]), (86, [1, 2, 0, 4, 3, 7]), (86, [0, 3, 1, 5, 2, 6]), (86, [0, 3, 1, 5, 2, 7]), (1185, [0, 1, 6, 7, 3, 2]), (86, [0, 4, 2, 5, 1, 6]), (86, [0, 4, 2, 5, 1, 7]), (1185, [0, 2, 6, 7, 4, 1]), (76, [0, 6, 7, 1, 2, 5]), (86, [1, 5, 3, 4, 0, 6]), (86, [1, 5, 3, 4, 0, 7]), (76, [1, 6, 7, 0, 3, 4]), (1185, [1, 3, 6, 7, 5, 0]), (1184, [0, 4, 6, 7, 5, 1]), (86, [2, 5, 4, 3, 0, 6]), (86, [2, 5, 4, 3, 0, 7]), (76, [2, 6, 7, 0, 4, 3]), (1184, [0, 3, 6, 7, 5, 2]), (1185, [2, 4, 6, 7, 5, 0]), (76, [5, 6, 7, 3, 4, 0]), (86, [3, 4, 5, 2, 1, 6]), (86, [3, 4, 5, 2, 1, 7]), (1184, [1, 2, 6, 7, 4, 3]), (76, [3, 6, 7, 1, 5, 2]), (76, [4, 6, 7, 2, 5, 1]), (1185, [3, 5, 6, 7, 4, 1]), (1185, [4, 5, 6, 7, 3, 2])]
theorem tagsOK83_6 : checkFootprintTags B83 6 tags83_6 = true := by decide +kernel
theorem labelsOK83_6 : checkTagLabels models6 tags83_6 = true := by decide +kernel


theorem score83_0 : Erdos23Certificate89H8.block0 B83 = (16819487603784391680000000000000) := by decide +kernel


theorem score83_1 : fastTagged1 B83 tags83_4 + 0 = (-62789881449930089675607643576320) := by decide +kernel


theorem score83_2 : Erdos23Certificate89H8.independentPairScore B83 + (tg3 B83 tags83_6 + 0) = (7124372055517327303534712640000) := by decide +kernel


theorem score83_3 : fastTagged4 B83 tags83_4 + 0 = (-2269052859181998318107013054720) := by decide +kernel


theorem score83_4 : taggedBlock4 B83 tags83_6 = (0) := by decide +kernel


theorem score83_5 : Erdos23Certificate89H8.block5 B83 = (0) := by decide +kernel


theorem score83_6 : taggedBlock6 B83 tags83_6 = (0) := by decide +kernel


theorem score83_7 : taggedBlock7 B83 tags83_6 = (28518850972834310809690200000000) := by decide +kernel


theorem score83_8 : fastTagged15 B83 tags83_4 + 0 = (0) := by decide +kernel


theorem score83_9 : taggedBlock9 B83 tags83_6 = (-1563312183614818560000000000000) := by decide +kernel


theorem score83_10 : fastTagged21 B83 tags83_4 + 0 = (-15131127338827776746161624880640) := by decide +kernel


theorem score83_11 : taggedBlock11 B83 tags83_6 = (0) := by decide +kernel


theorem score83_12 : taggedBlock12 B83 tags83_6 = (0) := by decide +kernel


theorem score83_13 : fastTagged29 B83 tags83_3 + 0 = (3912449594507244220470127718400) := by decide +kernel


theorem score83_14 : fastTagged30 B83 tags83_4 + 0 = (63349516255123725921274179386880) := by decide +kernel


theorem score83_15 : fastTagged31 B83 tags83_4 + 0 = (0) := by decide +kernel


theorem score83_16 : taggedBlock16 B83 tags83_6 = (-5862156556062280320000000000000) := by decide +kernel


theorem score83_17 : fastTagged37 B83 tags83_3 + 0 = (-37744646418761101685340068563200) := by decide +kernel


theorem score83_18 : taggedBlock18 B83 tags83_6 = (0) := by decide +kernel


theorem score83_19 : fastTagged43 B83 tags83_4 + 0 = (24255660802538445270806575710720) := by decide +kernel


theorem score83_20 : taggedBlock20 B83 tags83_6 = (0) := by decide +kernel


theorem score83_21 : fastTagged48 B83 tags83_3 + 0 = (260887926464070061331915308800) := by decide +kernel


theorem score83_22 : quadFast49 B83 tags83_2 + 0 = (426066708819665076988676544000) := by decide +kernel


theorem score83_23 : taggedBlock23 B83 tags83_6 = (0) := by decide +kernel


theorem score83_24 : fastTagged51 B83 tags83_2 + 0 = (-4705782345296142437589647616000) := by decide +kernel


theorem score83_25 : Erdos23Certificate89H8.block25 B83 = (-19603185820171075584000000000000) := by decide +kernel


theorem score83_26 : taggedBlock26 B83 tags83_6 = (0) := by decide +kernel


theorem score83_27 : Erdos23Certificate89H8.compressedBlock27 B83 = (4895138150075416320000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked83 : score (Erdos23Enumeration.matrix 8 0x8006113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B83 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B83 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B83 x y = Erdos23Certificate89H8Core.B83 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B83 symmetric Erdos23Certificate89H8Core.tags83_2  Erdos23Certificate89H8Core.tags83_3  Erdos23Certificate89H8Core.tags83_4  Erdos23Certificate89H8Core.tags83_6
    Erdos23Certificate89H8Core.tagsOK83_2 Erdos23Certificate89H8Core.labelsOK83_2 Erdos23Certificate89H8Core.tagsOK83_3 Erdos23Certificate89H8Core.labelsOK83_3 Erdos23Certificate89H8Core.tagsOK83_4 Erdos23Certificate89H8Core.labelsOK83_4 Erdos23Certificate89H8Core.tagsOK83_6 Erdos23Certificate89H8Core.labelsOK83_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score83_0, Erdos23Certificate89H8Core.score83_1, Erdos23Certificate89H8Core.score83_2, Erdos23Certificate89H8Core.score83_3, Erdos23Certificate89H8Core.score83_4, Erdos23Certificate89H8Core.score83_5, Erdos23Certificate89H8Core.score83_6, Erdos23Certificate89H8Core.score83_7, Erdos23Certificate89H8Core.score83_8, Erdos23Certificate89H8Core.score83_9, Erdos23Certificate89H8Core.score83_10, Erdos23Certificate89H8Core.score83_11, Erdos23Certificate89H8Core.score83_12, Erdos23Certificate89H8Core.score83_13, Erdos23Certificate89H8Core.score83_14, Erdos23Certificate89H8Core.score83_15, Erdos23Certificate89H8Core.score83_16, Erdos23Certificate89H8Core.score83_17, Erdos23Certificate89H8Core.score83_18, Erdos23Certificate89H8Core.score83_19, Erdos23Certificate89H8Core.score83_20, Erdos23Certificate89H8Core.score83_21, Erdos23Certificate89H8Core.score83_22, Erdos23Certificate89H8Core.score83_23, Erdos23Certificate89H8Core.score83_24, Erdos23Certificate89H8Core.score83_25, Erdos23Certificate89H8Core.score83_26, Erdos23Certificate89H8Core.score83_27]
  decide +kernel

end Erdos23Certificate89H8

