import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B344 : Matrix 8 := fromRows 8 #[198, 57, 57, 198, 6, 6, 9, 9]

def tags344_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK344_2 : checkFootprintTags B344 2 tags344_2 = true := by decide +kernel
theorem labelsOK344_2 : checkTagLabels models2 tags344_2 = true := by decide +kernel

def tags344_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (3, [7, 0, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 7, 4]), (1, [0, 6, 5]), (1, [0, 7, 5]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (3, [3, 1, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (3, [3, 2, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [3, 7, 4]), (1, [3, 6, 5]), (1, [3, 7, 5]), (3, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK344_3 : checkFootprintTags B344 3 tags344_3 = true := by decide +kernel
theorem labelsOK344_3 : checkTagLabels models3 tags344_3 = true := by decide +kernel

def tags344_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (30, [0, 3, 1, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (13, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (13, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (30, [0, 3, 2, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 2, 5, 6]), (13, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (3, [7, 0, 3, 4]), (3, [6, 0, 3, 5]), (3, [7, 0, 3, 5]), (30, [0, 3, 6, 7]), (1, [0, 6, 4, 5]), (1, [0, 7, 4, 5]), (3, [0, 6, 7, 4]), (3, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (11, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (13, [1, 3, 7, 4]), (13, [1, 3, 6, 5]), (13, [1, 3, 7, 5]), (11, [3, 1, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (13, [2, 3, 7, 4]), (13, [2, 3, 6, 5]), (13, [2, 3, 7, 5]), (11, [3, 2, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 6, 4, 5]), (1, [3, 7, 4, 5]), (3, [3, 6, 7, 4]), (3, [3, 6, 7, 5]), (0, [4, 5, 6, 7])]
theorem tagsOK344_4 : checkFootprintTags B344 4 tags344_4 = true := by decide +kernel
theorem labelsOK344_4 : checkTagLabels models4 tags344_4 = true := by decide +kernel

def tags344_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (3576, [0, 3, 4, 1, 2, 7]), (3576, [0, 3, 5, 1, 2, 6]), (3576, [0, 3, 5, 1, 2, 7]), (3294, [0, 3, 1, 2, 6, 7]), (3302, [1, 2, 0, 6, 4, 5]), (3302, [1, 2, 0, 7, 4, 5]), (1118, [0, 4, 1, 2, 6, 7]), (1118, [0, 5, 1, 2, 6, 7]), (1118, [1, 6, 0, 3, 4, 5]), (1118, [1, 7, 0, 3, 4, 5]), (3302, [0, 3, 1, 4, 6, 7]), (3302, [0, 3, 1, 5, 6, 7]), (1109, [0, 1, 4, 5, 6, 7]), (1118, [2, 6, 0, 3, 4, 5]), (1118, [2, 7, 0, 3, 4, 5]), (3302, [0, 3, 2, 4, 6, 7]), (3302, [0, 3, 2, 5, 6, 7]), (1109, [0, 2, 4, 5, 6, 7]), (30, [0, 3, 6, 7, 4, 5]), (3302, [1, 2, 3, 6, 4, 5]), (3302, [1, 2, 3, 7, 4, 5]), (1118, [3, 4, 1, 2, 6, 7]), (1118, [3, 5, 1, 2, 6, 7]), (30, [1, 2, 4, 5, 6, 7]), (1109, [1, 3, 6, 7, 4, 5]), (1109, [2, 3, 6, 7, 4, 5])]
theorem tagsOK344_6 : checkFootprintTags B344 6 tags344_6 = true := by decide +kernel
theorem labelsOK344_6 : checkTagLabels models6 tags344_6 = true := by decide +kernel


theorem score344_0 : Erdos23Certificate89H8.block0 B344 = (-47540796594370168320000000000000) := by decide +kernel


theorem score344_1 : fastTagged1 B344 tags344_4 + 0 = (0) := by decide +kernel


theorem score344_2 : Erdos23Certificate89H8.independentPairScore B344 + (tg3 B344 tags344_6 + 0) = (0) := by decide +kernel


theorem score344_3 : fastTagged4 B344 tags344_4 + 0 = (2360884847362823355676335045120) := by decide +kernel


theorem score344_4 : taggedBlock4 B344 tags344_6 = (-69728738428791914580185349888000) := by decide +kernel


theorem score344_5 : Erdos23Certificate89H8.block5 B344 = (-3345208679453921280000000000000) := by decide +kernel


theorem score344_6 : taggedBlock6 B344 tags344_6 = (0) := by decide +kernel


theorem score344_7 : taggedBlock7 B344 tags344_6 = (0) := by decide +kernel


theorem score344_8 : fastTagged15 B344 tags344_4 + 0 = (39287736547862297107815779512320) := by decide +kernel


theorem score344_9 : taggedBlock9 B344 tags344_6 = (201290090485894502400000000000000) := by decide +kernel


theorem score344_10 : fastTagged21 B344 tags344_4 + 0 = (2132859166144179020329027276800) := by decide +kernel


theorem score344_11 : taggedBlock11 B344 tags344_6 = (0) := by decide +kernel


theorem score344_12 : taggedBlock12 B344 tags344_6 = (-7915287774454663680000000000000) := by decide +kernel


theorem score344_13 : fastTagged29 B344 tags344_3 + 0 = (-8162498121538611088006468761600) := by decide +kernel


theorem score344_14 : fastTagged30 B344 tags344_4 + 0 = (-11739508237847455522665995888640) := by decide +kernel


theorem score344_15 : fastTagged31 B344 tags344_4 + 0 = (-451255595877483983072402657280) := by decide +kernel


theorem score344_16 : taggedBlock16 B344 tags344_6 = (-812706333796304640000000000000) := by decide +kernel


theorem score344_17 : fastTagged37 B344 tags344_3 + 0 = (-27711419043725926430059637452800) := by decide +kernel


theorem score344_18 : taggedBlock18 B344 tags344_6 = (0) := by decide +kernel


theorem score344_19 : fastTagged43 B344 tags344_4 + 0 = (-23253096764563101140371073003520) := by decide +kernel


theorem score344_20 : taggedBlock20 B344 tags344_6 = (-12953292255344770560000000000000) := by decide +kernel


theorem score344_21 : fastTagged48 B344 tags344_3 + 0 = (6903427995224501817429008409600) := by decide +kernel


theorem score344_22 : fastTagged49 B344 tags344_2 + 0 = (4375412857582306264544827392000) := by decide +kernel


theorem score344_23 : taggedBlock23 B344 tags344_6 = (-9039670450332318720000000000000) := by decide +kernel


theorem score344_24 : fastTagged51 B344 tags344_2 + 0 = (-7684835964404026340264789606400) := by decide +kernel


theorem score344_25 : Erdos23Certificate89H8.block25 B344 = (-23813058629656783872000000000000) := by decide +kernel


theorem score344_26 : taggedBlock26 B344 tags344_6 = (0) := by decide +kernel


theorem score344_27 : Erdos23Certificate89H8.compressedBlock27 B344 = (-2209399827570270720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked344 : score (Erdos23Enumeration.matrix 8 0x12499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B344 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B344 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B344 x y = Erdos23Certificate89H8Core.B344 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B344 symmetric Erdos23Certificate89H8Core.tags344_2  Erdos23Certificate89H8Core.tags344_3  Erdos23Certificate89H8Core.tags344_4  Erdos23Certificate89H8Core.tags344_6
    Erdos23Certificate89H8Core.tagsOK344_2 Erdos23Certificate89H8Core.labelsOK344_2 Erdos23Certificate89H8Core.tagsOK344_3 Erdos23Certificate89H8Core.labelsOK344_3 Erdos23Certificate89H8Core.tagsOK344_4 Erdos23Certificate89H8Core.labelsOK344_4 Erdos23Certificate89H8Core.tagsOK344_6 Erdos23Certificate89H8Core.labelsOK344_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score344_0, Erdos23Certificate89H8Core.score344_1, Erdos23Certificate89H8Core.score344_2, Erdos23Certificate89H8Core.score344_3, Erdos23Certificate89H8Core.score344_4, Erdos23Certificate89H8Core.score344_5, Erdos23Certificate89H8Core.score344_6, Erdos23Certificate89H8Core.score344_7, Erdos23Certificate89H8Core.score344_8, Erdos23Certificate89H8Core.score344_9, Erdos23Certificate89H8Core.score344_10, Erdos23Certificate89H8Core.score344_11, Erdos23Certificate89H8Core.score344_12, Erdos23Certificate89H8Core.score344_13, Erdos23Certificate89H8Core.score344_14, Erdos23Certificate89H8Core.score344_15, Erdos23Certificate89H8Core.score344_16, Erdos23Certificate89H8Core.score344_17, Erdos23Certificate89H8Core.score344_18, Erdos23Certificate89H8Core.score344_19, Erdos23Certificate89H8Core.score344_20, Erdos23Certificate89H8Core.score344_21, Erdos23Certificate89H8Core.score344_22, Erdos23Certificate89H8Core.score344_23, Erdos23Certificate89H8Core.score344_24, Erdos23Certificate89H8Core.score344_25, Erdos23Certificate89H8Core.score344_26, Erdos23Certificate89H8Core.score344_27]
  decide +kernel

end Erdos23Certificate89H8
