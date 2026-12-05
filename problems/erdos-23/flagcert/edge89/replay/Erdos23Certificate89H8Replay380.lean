import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B380 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 70, 73, 176, 64]

def tags380_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK380_2 : checkFootprintTags B380 2 tags380_2 = true := by decide +kernel
theorem labelsOK380_2 : checkTagLabels models2 tags380_2 = true := by decide +kernel

def tags380_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [4, 6, 0]), (0, [0, 4, 7]), (3, [5, 0, 6]), (1, [0, 5, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (1, [5, 6, 1]), (0, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (1, [6, 7, 2]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (3, [5, 3, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (3, [6, 4, 5]), (0, [4, 5, 7]), (3, [6, 4, 7]), (3, [6, 5, 7])]
theorem tagsOK380_3 : checkFootprintTags B380 3 tags380_3 = true := by decide +kernel
theorem labelsOK380_3 : checkTagLabels models3 tags380_3 = true := by decide +kernel

def tags380_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [1, 4, 6, 0]), (3, [1, 0, 4, 7]), (13, [0, 5, 6, 1]), (3, [0, 1, 5, 7]), (12, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [2, 4, 6, 0]), (3, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (3, [0, 2, 5, 7]), (12, [0, 6, 7, 2]), (3, [5, 0, 3, 4]), (1, [4, 6, 0, 3]), (0, [0, 3, 4, 7]), (11, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (1, [6, 7, 0, 3]), (13, [5, 6, 4, 0]), (1, [0, 5, 4, 7]), (3, [6, 4, 7, 0]), (13, [5, 6, 7, 0]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (1, [5, 6, 1, 2]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (13, [3, 5, 6, 1]), (3, [3, 1, 5, 7]), (12, [1, 6, 7, 3]), (13, [4, 6, 5, 1]), (1, [1, 4, 5, 7]), (13, [4, 6, 7, 1]), (3, [6, 5, 7, 1]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (13, [3, 5, 6, 2]), (3, [3, 2, 5, 7]), (12, [2, 6, 7, 3]), (13, [4, 6, 5, 2]), (1, [2, 4, 5, 7]), (13, [4, 6, 7, 2]), (3, [6, 5, 7, 2]), (13, [5, 6, 4, 3]), (1, [3, 5, 4, 7]), (3, [6, 4, 7, 3]), (13, [5, 6, 7, 3]), (11, [6, 4, 5, 7])]
theorem tagsOK380_4 : checkFootprintTags B380 4 tags380_4 = true := by decide +kernel
theorem labelsOK380_4 : checkTagLabels models4 tags380_4 = true := by decide +kernel

def tags380_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 4, 6, 0, 3]), (222, [1, 2, 0, 3, 4, 7]), (3302, [0, 3, 5, 6, 1, 2]), (222, [0, 3, 1, 2, 5, 7]), (3296, [0, 3, 6, 7, 1, 2]), (3308, [0, 4, 6, 5, 1, 2]), (94, [0, 4, 1, 2, 5, 7]), (3298, [4, 0, 6, 7, 1, 2]), (1110, [0, 6, 5, 7, 1, 2]), (3308, [1, 5, 6, 4, 0, 3]), (94, [1, 5, 0, 3, 4, 7]), (1110, [1, 6, 4, 7, 0, 3]), (3298, [5, 1, 6, 7, 0, 3]), (1260, [6, 0, 1, 4, 5, 7]), (3308, [2, 5, 6, 4, 0, 3]), (94, [2, 5, 0, 3, 4, 7]), (1110, [2, 6, 4, 7, 0, 3]), (3298, [5, 2, 6, 7, 0, 3]), (1260, [6, 0, 2, 4, 5, 7]), (1109, [5, 6, 4, 7, 0, 3]), (3308, [3, 4, 6, 5, 1, 2]), (94, [3, 4, 1, 2, 5, 7]), (3298, [4, 3, 6, 7, 1, 2]), (1110, [3, 6, 5, 7, 1, 2]), (1109, [4, 6, 5, 7, 1, 2]), (1260, [6, 1, 3, 5, 4, 7]), (1260, [6, 2, 3, 5, 4, 7])]
theorem tagsOK380_6 : checkFootprintTags B380 6 tags380_6 = true := by decide +kernel
theorem labelsOK380_6 : checkTagLabels models6 tags380_6 = true := by decide +kernel


theorem score380_0 : Erdos23Certificate89H8.block0 B380 = (-34668739754739256320000000000000) := by decide +kernel


theorem score380_1 : fastTagged1 B380 tags380_4 + 0 = (-3999986246311251122885078292480) := by decide +kernel


theorem score380_2 : Erdos23Certificate89H8.independentPairScore B380 + (tg3 B380 tags380_6 + 0) = (0) := by decide +kernel


theorem score380_3 : fastTagged4 B380 tags380_4 + 0 = (-1178593964362908583369319045760) := by decide +kernel


theorem score380_4 : taggedBlock4 B380 tags380_6 = (40065783231760680494532491136000) := by decide +kernel


theorem score380_5 : Erdos23Certificate89H8.block5 B380 = (649335495354416640000000000000) := by decide +kernel


theorem score380_6 : taggedBlock6 B380 tags380_6 = (-7037908163944109055089418240000) := by decide +kernel


theorem score380_7 : taggedBlock7 B380 tags380_6 = (0) := by decide +kernel


theorem score380_8 : fastTagged15 B380 tags380_4 + 0 = (34174608095491529043609981066240) := by decide +kernel


theorem score380_9 : taggedBlock9 B380 tags380_6 = (-17832112886945871360000000000000) := by decide +kernel


theorem score380_10 : fastTagged21 B380 tags380_4 + 0 = (5391097836336106702954677780480) := by decide +kernel


theorem score380_11 : taggedBlock11 B380 tags380_6 = (-16144256324387204123694135552000) := by decide +kernel


theorem score380_12 : taggedBlock12 B380 tags380_6 = (-22148800876717764480000000000000) := by decide +kernel


theorem score380_13 : fastTagged29 B380 tags380_3 + 0 = (17643417798555196954327219968000) := by decide +kernel


theorem score380_14 : fastTagged30 B380 tags380_4 + 0 = (387897537321826451385204372480) := by decide +kernel


theorem score380_15 : fastTagged31 B380 tags380_4 + 0 = (5797411037289037484412973992960) := by decide +kernel


theorem score380_16 : taggedBlock16 B380 tags380_6 = (0) := by decide +kernel


theorem score380_17 : fastTagged37 B380 tags380_3 + 0 = (16693977760885548960868572710400) := by decide +kernel


theorem score380_18 : taggedBlock18 B380 tags380_6 = (49913762914081059840000000000000) := by decide +kernel


theorem score380_19 : fastTagged43 B380 tags380_4 + 0 = (-21155828005878752962165662074880) := by decide +kernel


theorem score380_20 : taggedBlock20 B380 tags380_6 = (-12720503484592485120000000000000) := by decide +kernel


theorem score380_21 : fastTagged48 B380 tags380_3 + 0 = (-3005502638103698073031208179200) := by decide +kernel


theorem score380_22 : fastTagged49 B380 tags380_2 + 0 = (-208442888226206289286114176000) := by decide +kernel


theorem score380_23 : taggedBlock23 B380 tags380_6 = (0) := by decide +kernel


theorem score380_24 : fastTagged51 B380 tags380_2 + 0 = (4677631766186443990948906329600) := by decide +kernel


theorem score380_25 : Erdos23Certificate89H8.block25 B380 = (-32060871604329765120000000000000) := by decide +kernel


theorem score380_26 : taggedBlock26 B380 tags380_6 = (0) := by decide +kernel


theorem score380_27 : Erdos23Certificate89H8.compressedBlock27 B380 = (-3352995696663486720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked380 : score (Erdos23Enumeration.matrix 8 0x81825b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B380 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B380 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B380 x y = Erdos23Certificate89H8Core.B380 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B380 symmetric Erdos23Certificate89H8Core.tags380_2  Erdos23Certificate89H8Core.tags380_3  Erdos23Certificate89H8Core.tags380_4  Erdos23Certificate89H8Core.tags380_6
    Erdos23Certificate89H8Core.tagsOK380_2 Erdos23Certificate89H8Core.labelsOK380_2 Erdos23Certificate89H8Core.tagsOK380_3 Erdos23Certificate89H8Core.labelsOK380_3 Erdos23Certificate89H8Core.tagsOK380_4 Erdos23Certificate89H8Core.labelsOK380_4 Erdos23Certificate89H8Core.tagsOK380_6 Erdos23Certificate89H8Core.labelsOK380_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score380_0, Erdos23Certificate89H8Core.score380_1, Erdos23Certificate89H8Core.score380_2, Erdos23Certificate89H8Core.score380_3, Erdos23Certificate89H8Core.score380_4, Erdos23Certificate89H8Core.score380_5, Erdos23Certificate89H8Core.score380_6, Erdos23Certificate89H8Core.score380_7, Erdos23Certificate89H8Core.score380_8, Erdos23Certificate89H8Core.score380_9, Erdos23Certificate89H8Core.score380_10, Erdos23Certificate89H8Core.score380_11, Erdos23Certificate89H8Core.score380_12, Erdos23Certificate89H8Core.score380_13, Erdos23Certificate89H8Core.score380_14, Erdos23Certificate89H8Core.score380_15, Erdos23Certificate89H8Core.score380_16, Erdos23Certificate89H8Core.score380_17, Erdos23Certificate89H8Core.score380_18, Erdos23Certificate89H8Core.score380_19, Erdos23Certificate89H8Core.score380_20, Erdos23Certificate89H8Core.score380_21, Erdos23Certificate89H8Core.score380_22, Erdos23Certificate89H8Core.score380_23, Erdos23Certificate89H8Core.score380_24, Erdos23Certificate89H8Core.score380_25, Erdos23Certificate89H8Core.score380_26, Erdos23Certificate89H8Core.score380_27]
  decide +kernel

end Erdos23Certificate89H8
