import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B35 : Matrix 8 := fromRows 8 #[254, 1, 1, 1, 1, 1, 1, 1]

def tags35_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK35_2 : checkFootprintTags B35 2 tags35_2 = true := by decide +kernel
theorem labelsOK35_2 : checkTagLabels models2 tags35_2 = true := by decide +kernel

def tags35_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (3, [0, 3, 4]), (3, [0, 3, 5]), (3, [0, 3, 6]), (3, [0, 3, 7]), (3, [0, 4, 5]), (3, [0, 4, 6]), (3, [0, 4, 7]), (3, [0, 5, 6]), (3, [0, 5, 7]), (3, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK35_3 : checkFootprintTags B35 3 tags35_3 = true := by decide +kernel
theorem labelsOK35_3 : checkTagLabels models3 tags35_3 = true := by decide +kernel

def tags35_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (11, [0, 1, 3, 5]), (11, [0, 1, 3, 6]), (11, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (11, [0, 1, 4, 6]), (11, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (11, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [0, 2, 3, 4]), (11, [0, 2, 3, 5]), (11, [0, 2, 3, 6]), (11, [0, 2, 3, 7]), (11, [0, 2, 4, 5]), (11, [0, 2, 4, 6]), (11, [0, 2, 4, 7]), (11, [0, 2, 5, 6]), (11, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (11, [0, 3, 4, 5]), (11, [0, 3, 4, 6]), (11, [0, 3, 4, 7]), (11, [0, 3, 5, 6]), (11, [0, 3, 5, 7]), (11, [0, 3, 6, 7]), (11, [0, 4, 5, 6]), (11, [0, 4, 5, 7]), (11, [0, 4, 6, 7]), (11, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK35_4 : checkFootprintTags B35 4 tags35_4 = true := by decide +kernel
theorem labelsOK35_4 : checkTagLabels models4 tags35_4 = true := by decide +kernel

def tags35_6 : List (RootTag 8) := [(1099, [0, 1, 2, 3, 4, 5]), (1099, [0, 1, 2, 3, 4, 6]), (1099, [0, 1, 2, 3, 4, 7]), (1099, [0, 1, 2, 3, 5, 6]), (1099, [0, 1, 2, 3, 5, 7]), (1099, [0, 1, 2, 3, 6, 7]), (1099, [0, 1, 2, 4, 5, 6]), (1099, [0, 1, 2, 4, 5, 7]), (1099, [0, 1, 2, 4, 6, 7]), (1099, [0, 1, 2, 5, 6, 7]), (1099, [0, 1, 3, 4, 5, 6]), (1099, [0, 1, 3, 4, 5, 7]), (1099, [0, 1, 3, 4, 6, 7]), (1099, [0, 1, 3, 5, 6, 7]), (1099, [0, 1, 4, 5, 6, 7]), (1099, [0, 2, 3, 4, 5, 6]), (1099, [0, 2, 3, 4, 5, 7]), (1099, [0, 2, 3, 4, 6, 7]), (1099, [0, 2, 3, 5, 6, 7]), (1099, [0, 2, 4, 5, 6, 7]), (1099, [0, 3, 4, 5, 6, 7]), (0, [1, 2, 3, 4, 5, 6]), (0, [1, 2, 3, 4, 5, 7]), (0, [1, 2, 3, 4, 6, 7]), (0, [1, 2, 3, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK35_6 : checkFootprintTags B35 6 tags35_6 = true := by decide +kernel
theorem labelsOK35_6 : checkTagLabels models6 tags35_6 = true := by decide +kernel


theorem score35_0 : Erdos23Certificate89H8.block0 B35 = (16819487603784391680000000000000) := by decide +kernel


theorem score35_1 : fastTagged1 B35 tags35_4 + 0 = (0) := by decide +kernel


theorem score35_2 : Erdos23Certificate89H8.independentPairScore B35 + (tg3 B35 tags35_6 + 0) = (-399938621254457725440000000000000) := by decide +kernel


theorem score35_3 : fastTagged4 B35 tags35_4 + 0 = (35259653615862978341032194432000) := by decide +kernel


theorem score35_4 : taggedBlock4 B35 tags35_6 = (0) := by decide +kernel


theorem score35_5 : Erdos23Certificate89H8.block5 B35 = (0) := by decide +kernel


theorem score35_6 : taggedBlock6 B35 tags35_6 = (0) := by decide +kernel


theorem score35_7 : taggedBlock7 B35 tags35_6 = (0) := by decide +kernel


theorem score35_8 : fastTagged15 B35 tags35_4 + 0 = (0) := by decide +kernel


theorem score35_9 : taggedBlock9 B35 tags35_6 = (0) := by decide +kernel


theorem score35_10 : fastTagged21 B35 tags35_4 + 0 = (0) := by decide +kernel


theorem score35_11 : taggedBlock11 B35 tags35_6 = (0) := by decide +kernel


theorem score35_12 : taggedBlock12 B35 tags35_6 = (0) := by decide +kernel


theorem score35_13 : fastTagged29 B35 tags35_3 + 0 = (0) := by decide +kernel


theorem score35_14 : fastTagged30 B35 tags35_4 + 0 = (0) := by decide +kernel


theorem score35_15 : fastTagged31 B35 tags35_4 + 0 = (302006805435249553591990063488000) := by decide +kernel


theorem score35_16 : taggedBlock16 B35 tags35_6 = (0) := by decide +kernel


theorem score35_17 : fastTagged37 B35 tags35_3 + 0 = (0) := by decide +kernel


theorem score35_18 : taggedBlock18 B35 tags35_6 = (0) := by decide +kernel


theorem score35_19 : fastTagged43 B35 tags35_4 + 0 = (0) := by decide +kernel


theorem score35_20 : taggedBlock20 B35 tags35_6 = (0) := by decide +kernel


theorem score35_21 : fastTagged48 B35 tags35_3 + 0 = (-30485323127144061088099719840000) := by decide +kernel


theorem score35_22 : quadFast49 B35 tags35_2 + 0 = (0) := by decide +kernel


theorem score35_23 : taggedBlock23 B35 tags35_6 = (0) := by decide +kernel


theorem score35_24 : fastTagged51 B35 tags35_2 + 0 = (81088465885522681536248760000000) := by decide +kernel


theorem score35_25 : Erdos23Certificate89H8.block25 B35 = (27350156630679886080000000000000) := by decide +kernel


theorem score35_26 : taggedBlock26 B35 tags35_6 = (85968963474150556800000000000000) := by decide +kernel


theorem score35_27 : Erdos23Certificate89H8.compressedBlock27 B35 = (-118190222198016534720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked35 : score (Erdos23Enumeration.matrix 8 0x20844b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B35 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B35 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B35 x y = Erdos23Certificate89H8Core.B35 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B35 symmetric Erdos23Certificate89H8Core.tags35_2  Erdos23Certificate89H8Core.tags35_3  Erdos23Certificate89H8Core.tags35_4  Erdos23Certificate89H8Core.tags35_6
    Erdos23Certificate89H8Core.tagsOK35_2 Erdos23Certificate89H8Core.labelsOK35_2 Erdos23Certificate89H8Core.tagsOK35_3 Erdos23Certificate89H8Core.labelsOK35_3 Erdos23Certificate89H8Core.tagsOK35_4 Erdos23Certificate89H8Core.labelsOK35_4 Erdos23Certificate89H8Core.tagsOK35_6 Erdos23Certificate89H8Core.labelsOK35_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score35_0, Erdos23Certificate89H8Core.score35_1, Erdos23Certificate89H8Core.score35_2, Erdos23Certificate89H8Core.score35_3, Erdos23Certificate89H8Core.score35_4, Erdos23Certificate89H8Core.score35_5, Erdos23Certificate89H8Core.score35_6, Erdos23Certificate89H8Core.score35_7, Erdos23Certificate89H8Core.score35_8, Erdos23Certificate89H8Core.score35_9, Erdos23Certificate89H8Core.score35_10, Erdos23Certificate89H8Core.score35_11, Erdos23Certificate89H8Core.score35_12, Erdos23Certificate89H8Core.score35_13, Erdos23Certificate89H8Core.score35_14, Erdos23Certificate89H8Core.score35_15, Erdos23Certificate89H8Core.score35_16, Erdos23Certificate89H8Core.score35_17, Erdos23Certificate89H8Core.score35_18, Erdos23Certificate89H8Core.score35_19, Erdos23Certificate89H8Core.score35_20, Erdos23Certificate89H8Core.score35_21, Erdos23Certificate89H8Core.score35_22, Erdos23Certificate89H8Core.score35_23, Erdos23Certificate89H8Core.score35_24, Erdos23Certificate89H8Core.score35_25, Erdos23Certificate89H8Core.score35_26, Erdos23Certificate89H8Core.score35_27]
  decide +kernel

end Erdos23Certificate89H8

