import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B21 : Matrix 8 := fromRows 8 #[50, 1, 200, 4, 1, 1, 4, 4]

def tags21_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK21_2 : checkFootprintTags B21 2 tags21_2 = true := by decide +kernel
theorem labelsOK21_2 : checkTagLabels models2 tags21_2 = true := by decide +kernel

def tags21_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (1, [2, 6, 0]), (1, [2, 7, 0]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [2, 6, 1]), (1, [2, 7, 1]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (3, [2, 3, 7]), (0, [2, 4, 5]), (1, [2, 6, 4]), (1, [2, 7, 4]), (1, [2, 6, 5]), (1, [2, 7, 5]), (3, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK21_3 : checkFootprintTags B21 3 tags21_3 = true := by decide +kernel
theorem labelsOK21_3 : checkTagLabels models3 tags21_3 = true := by decide +kernel

def tags21_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (12, [0, 2, 6, 1]), (12, [0, 2, 7, 1]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (3, [2, 3, 6, 0]), (3, [2, 3, 7, 0]), (3, [0, 4, 5, 2]), (12, [0, 2, 6, 4]), (12, [0, 2, 7, 4]), (12, [0, 2, 6, 5]), (12, [0, 2, 7, 5]), (3, [2, 6, 7, 0]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (3, [2, 3, 6, 1]), (3, [2, 3, 7, 1]), (0, [1, 2, 4, 5]), (1, [2, 6, 1, 4]), (1, [2, 7, 1, 4]), (1, [2, 6, 1, 5]), (1, [2, 7, 1, 5]), (3, [2, 6, 7, 1]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (3, [2, 3, 6, 4]), (3, [2, 3, 7, 4]), (3, [2, 3, 6, 5]), (3, [2, 3, 7, 5]), (11, [2, 3, 6, 7]), (1, [2, 6, 4, 5]), (1, [2, 7, 4, 5]), (3, [2, 6, 7, 4]), (3, [2, 6, 7, 5]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK21_4 : checkFootprintTags B21 4 tags21_4 = true := by decide +kernel
theorem labelsOK21_4 : checkTagLabels models4 tags21_4 = true := by decide +kernel

def tags21_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1108, [0, 2, 3, 6, 1, 4]), (1108, [0, 2, 3, 7, 1, 4]), (1108, [0, 2, 3, 6, 1, 5]), (1108, [0, 2, 3, 7, 1, 5]), (1100, [2, 0, 1, 3, 6, 7]), (1100, [0, 2, 6, 1, 4, 5]), (1100, [0, 2, 7, 1, 4, 5]), (1108, [0, 2, 6, 7, 1, 4]), (1108, [0, 2, 6, 7, 1, 5]), (11, [0, 1, 4, 5, 3, 6]), (11, [0, 1, 4, 5, 3, 7]), (3, [0, 1, 4, 3, 6, 7]), (3, [0, 1, 5, 3, 6, 7]), (11, [0, 1, 4, 5, 6, 7]), (1108, [0, 2, 3, 6, 4, 5]), (1108, [0, 2, 3, 7, 4, 5]), (1100, [2, 0, 4, 3, 6, 7]), (1100, [2, 0, 5, 3, 6, 7]), (1108, [0, 2, 6, 7, 4, 5]), (3, [0, 4, 5, 3, 6, 7]), (3, [2, 3, 6, 1, 4, 5]), (3, [2, 3, 7, 1, 4, 5]), (11, [2, 3, 6, 7, 1, 4]), (11, [2, 3, 6, 7, 1, 5]), (3, [2, 6, 7, 1, 4, 5]), (0, [1, 3, 4, 5, 6, 7]), (11, [2, 3, 6, 7, 4, 5])]
theorem tagsOK21_6 : checkFootprintTags B21 6 tags21_6 = true := by decide +kernel
theorem labelsOK21_6 : checkTagLabels models6 tags21_6 = true := by decide +kernel


theorem score21_0 : Erdos23Certificate89H8.block0 B21 = (29691544443415303680000000000000) := by decide +kernel


theorem score21_1 : fastTagged1 B21 tags21_4 + 0 = (104985657284520404606578744343040) := by decide +kernel


theorem score21_2 : Erdos23Certificate89H8.independentPairScore B21 + (tg3 B21 tags21_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score21_3 : fastTagged4 B21 tags21_4 + 0 = (-2371380050515703102830408608000) := by decide +kernel


theorem score21_4 : taggedBlock4 B21 tags21_6 = (0) := by decide +kernel


theorem score21_5 : Erdos23Certificate89H8.block5 B21 = (-1483368082312596480000000000000) := by decide +kernel


theorem score21_6 : taggedBlock6 B21 tags21_6 = (-39759335949848739840000000000000) := by decide +kernel


theorem score21_7 : taggedBlock7 B21 tags21_6 = (0) := by decide +kernel


theorem score21_8 : fastTagged15 B21 tags21_4 + 0 = (0) := by decide +kernel


theorem score21_9 : taggedBlock9 B21 tags21_6 = (0) := by decide +kernel


theorem score21_10 : fastTagged21 B21 tags21_4 + 0 = (0) := by decide +kernel


theorem score21_11 : taggedBlock11 B21 tags21_6 = (-90027027572123725098976300032000) := by decide +kernel


theorem score21_12 : taggedBlock12 B21 tags21_6 = (0) := by decide +kernel


theorem score21_13 : fastTagged29 B21 tags21_3 + 0 = (0) := by decide +kernel


theorem score21_14 : fastTagged30 B21 tags21_4 + 0 = (72239838682381123769340801315840) := by decide +kernel


theorem score21_15 : fastTagged31 B21 tags21_4 + 0 = (20789376493448040608909347430400) := by decide +kernel


theorem score21_16 : taggedBlock16 B21 tags21_6 = (-29402502304131115298883152640000) := by decide +kernel


theorem score21_17 : fastTagged37 B21 tags21_3 + 0 = (6966237889978497209667413548800) := by decide +kernel


theorem score21_18 : taggedBlock18 B21 tags21_6 = (0) := by decide +kernel


theorem score21_19 : fastTagged43 B21 tags21_4 + 0 = (8187167476718119813823678338560) := by decide +kernel


theorem score21_20 : taggedBlock20 B21 tags21_6 = (0) := by decide +kernel


theorem score21_21 : fastTagged48 B21 tags21_3 + 0 = (-22971154584385278725176023840000) := by decide +kernel


theorem score21_22 : fastTagged49 B21 tags21_2 + 0 = (-9928338762284456585175409536000) := by decide +kernel


theorem score21_23 : taggedBlock23 B21 tags21_6 = (0) := by decide +kernel


theorem score21_24 : fastTagged51 B21 tags21_2 + 0 = (5004838434899250626054266598400) := by decide +kernel


theorem score21_25 : Erdos23Certificate89H8.block25 B21 = (8195549958667475712000000000000) := by decide +kernel


theorem score21_26 : taggedBlock26 B21 tags21_6 = (0) := by decide +kernel


theorem score21_27 : Erdos23Certificate89H8.compressedBlock27 B21 = (-3144702768992547840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked21 : score (Erdos23Enumeration.matrix 8 0x820461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B21 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B21 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B21 x y = Erdos23Certificate89H8Core.B21 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B21 symmetric Erdos23Certificate89H8Core.tags21_2  Erdos23Certificate89H8Core.tags21_3  Erdos23Certificate89H8Core.tags21_4  Erdos23Certificate89H8Core.tags21_6
    Erdos23Certificate89H8Core.tagsOK21_2 Erdos23Certificate89H8Core.labelsOK21_2 Erdos23Certificate89H8Core.tagsOK21_3 Erdos23Certificate89H8Core.labelsOK21_3 Erdos23Certificate89H8Core.tagsOK21_4 Erdos23Certificate89H8Core.labelsOK21_4 Erdos23Certificate89H8Core.tagsOK21_6 Erdos23Certificate89H8Core.labelsOK21_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score21_0, Erdos23Certificate89H8Core.score21_1, Erdos23Certificate89H8Core.score21_2, Erdos23Certificate89H8Core.score21_3, Erdos23Certificate89H8Core.score21_4, Erdos23Certificate89H8Core.score21_5, Erdos23Certificate89H8Core.score21_6, Erdos23Certificate89H8Core.score21_7, Erdos23Certificate89H8Core.score21_8, Erdos23Certificate89H8Core.score21_9, Erdos23Certificate89H8Core.score21_10, Erdos23Certificate89H8Core.score21_11, Erdos23Certificate89H8Core.score21_12, Erdos23Certificate89H8Core.score21_13, Erdos23Certificate89H8Core.score21_14, Erdos23Certificate89H8Core.score21_15, Erdos23Certificate89H8Core.score21_16, Erdos23Certificate89H8Core.score21_17, Erdos23Certificate89H8Core.score21_18, Erdos23Certificate89H8Core.score21_19, Erdos23Certificate89H8Core.score21_20, Erdos23Certificate89H8Core.score21_21, Erdos23Certificate89H8Core.score21_22, Erdos23Certificate89H8Core.score21_23, Erdos23Certificate89H8Core.score21_24, Erdos23Certificate89H8Core.score21_25, Erdos23Certificate89H8Core.score21_26, Erdos23Certificate89H8Core.score21_27]
  decide +kernel

end Erdos23Certificate89H8
