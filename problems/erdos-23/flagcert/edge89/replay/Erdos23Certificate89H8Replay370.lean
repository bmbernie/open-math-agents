import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B370 : Matrix 8 := fromRows 8 #[102, 25, 25, 166, 198, 9, 17, 24]

def tags370_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (1, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK370_2 : checkFootprintTags B370 2 tags370_2 = true := by decide +kernel
theorem labelsOK370_2 : checkTagLabels models2 tags370_2 = true := by decide +kernel

def tags370_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [3, 7, 0]), (1, [0, 5, 4]), (3, [6, 0, 4]), (1, [4, 7, 0]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (3, [4, 1, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (3, [3, 2, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (3, [4, 2, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (3, [7, 3, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (1, [3, 7, 6]), (1, [4, 6, 5]), (1, [4, 7, 5]), (3, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK370_3 : checkFootprintTags B370 3 tags370_3 = true := by decide +kernel
theorem labelsOK370_3 : checkTagLabels models3 tags370_3 = true := by decide +kernel

def tags370_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (13, [1, 3, 7, 0]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (13, [1, 4, 7, 0]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (13, [2, 3, 7, 0]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (13, [2, 4, 7, 0]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (3, [7, 3, 4, 0]), (13, [0, 5, 3, 6]), (13, [3, 5, 0, 7]), (12, [0, 3, 7, 6]), (13, [0, 6, 4, 5]), (12, [0, 4, 7, 5]), (13, [4, 6, 0, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (11, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (30, [1, 7, 3, 4]), (3, [3, 1, 5, 6]), (11, [3, 1, 5, 7]), (3, [3, 1, 7, 6]), (3, [4, 1, 6, 5]), (3, [4, 1, 7, 5]), (11, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (30, [2, 7, 3, 4]), (3, [3, 2, 5, 6]), (11, [3, 2, 5, 7]), (3, [3, 2, 7, 6]), (3, [4, 2, 6, 5]), (3, [4, 2, 7, 5]), (11, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (12, [3, 4, 6, 5]), (13, [3, 7, 4, 5]), (13, [4, 7, 3, 6]), (3, [3, 5, 7, 6]), (3, [4, 6, 7, 5])]
theorem tagsOK370_4 : checkFootprintTags B370 4 tags370_4 = true := by decide +kernel
theorem labelsOK370_4 : checkTagLabels models4 tags370_4 = true := by decide +kernel

def tags370_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (3576, [1, 2, 7, 3, 4, 0]), (1246, [0, 3, 1, 2, 5, 6]), (1246, [3, 0, 1, 2, 5, 7]), (1182, [0, 3, 1, 2, 7, 6]), (1246, [0, 4, 1, 2, 6, 5]), (1182, [0, 4, 1, 2, 7, 5]), (1246, [4, 0, 1, 2, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (3448, [0, 3, 4, 1, 6, 5]), (3448, [1, 5, 7, 3, 4, 0]), (3448, [1, 6, 7, 4, 3, 0]), (1182, [0, 3, 1, 5, 7, 6]), (1182, [0, 4, 1, 6, 7, 5]), (3448, [0, 3, 4, 2, 6, 5]), (3448, [2, 5, 7, 3, 4, 0]), (3448, [2, 6, 7, 4, 3, 0]), (1182, [0, 3, 2, 5, 7, 6]), (1182, [0, 4, 2, 6, 7, 5]), (3440, [0, 3, 4, 7, 6, 5]), (1182, [3, 4, 1, 2, 6, 5]), (1246, [3, 4, 1, 2, 7, 5]), (1246, [4, 3, 1, 2, 7, 6]), (75, [3, 1, 2, 5, 7, 6]), (75, [4, 1, 2, 6, 7, 5]), (1182, [3, 4, 1, 7, 6, 5]), (1182, [3, 4, 2, 7, 6, 5])]
theorem tagsOK370_6 : checkFootprintTags B370 6 tags370_6 = true := by decide +kernel
theorem labelsOK370_6 : checkTagLabels models6 tags370_6 = true := by decide +kernel


theorem score370_0 : Erdos23Certificate89H8.block0 B370 = (-47540796594370168320000000000000) := by decide +kernel


theorem score370_1 : fastTagged1 B370 tags370_4 + 0 = (4928377960153276970170073207040) := by decide +kernel


theorem score370_2 : Erdos23Certificate89H8.independentPairScore B370 + (tg3 B370 tags370_6 + 0) = (0) := by decide +kernel


theorem score370_3 : fastTagged4 B370 tags370_4 + 0 = (-662912951348277018106757867520) := by decide +kernel


theorem score370_4 : taggedBlock4 B370 tags370_6 = (48793194022055829785684828352000) := by decide +kernel


theorem score370_5 : Erdos23Certificate89H8.block5 B370 = (6229183329515139840000000000000) := by decide +kernel


theorem score370_6 : taggedBlock6 B370 tags370_6 = (-42230233113439051393649266176000) := by decide +kernel


theorem score370_7 : taggedBlock7 B370 tags370_6 = (35339657458608937033230951936000) := by decide +kernel


theorem score370_8 : fastTagged15 B370 tags370_4 + 0 = (3932843500921429493703516643200) := by decide +kernel


theorem score370_9 : taggedBlock9 B370 tags370_6 = (0) := by decide +kernel


theorem score370_10 : fastTagged21 B370 tags370_4 + 0 = (-5126675992798899475839922145280) := by decide +kernel


theorem score370_11 : taggedBlock11 B370 tags370_6 = (7038954857830452480000000000000) := by decide +kernel


theorem score370_12 : taggedBlock12 B370 tags370_6 = (0) := by decide +kernel


theorem score370_13 : fastTagged29 B370 tags370_3 + 0 = (-8886977603674950696174755481600) := by decide +kernel


theorem score370_14 : fastTagged30 B370 tags370_4 + 0 = (0) := by decide +kernel


theorem score370_15 : fastTagged31 B370 tags370_4 + 0 = (-900905928671168276179094069760) := by decide +kernel


theorem score370_16 : taggedBlock16 B370 tags370_6 = (22987979155952616960000000000000) := by decide +kernel


theorem score370_17 : fastTagged37 B370 tags370_3 + 0 = (-28565401675665363752605646592000) := by decide +kernel


theorem score370_18 : taggedBlock18 B370 tags370_6 = (3069879903254656800000000000000) := by decide +kernel


theorem score370_19 : fastTagged43 B370 tags370_4 + 0 = (26213205153588559967010794434560) := by decide +kernel


theorem score370_20 : taggedBlock20 B370 tags370_6 = (0) := by decide +kernel


theorem score370_21 : fastTagged48 B370 tags370_3 + 0 = (2235530917912542153052480531200) := by decide +kernel


theorem score370_22 : fastTagged49 B370 tags370_2 + 0 = (-5636174725300596592686766272000) := by decide +kernel


theorem score370_23 : taggedBlock23 B370 tags370_6 = (0) := by decide +kernel


theorem score370_24 : fastTagged51 B370 tags370_2 + 0 = (390339667944597847059540633600) := by decide +kernel


theorem score370_25 : Erdos23Certificate89H8.block25 B370 = (-22421420827458073344000000000000) := by decide +kernel


theorem score370_26 : taggedBlock26 B370 tags370_6 = (0) := by decide +kernel


theorem score370_27 : Erdos23Certificate89H8.compressedBlock27 B370 = (713421864374345280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked370 : score (Erdos23Enumeration.matrix 8 0x308a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B370 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B370 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B370 x y = Erdos23Certificate89H8Core.B370 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B370 symmetric Erdos23Certificate89H8Core.tags370_2  Erdos23Certificate89H8Core.tags370_3  Erdos23Certificate89H8Core.tags370_4  Erdos23Certificate89H8Core.tags370_6
    Erdos23Certificate89H8Core.tagsOK370_2 Erdos23Certificate89H8Core.labelsOK370_2 Erdos23Certificate89H8Core.tagsOK370_3 Erdos23Certificate89H8Core.labelsOK370_3 Erdos23Certificate89H8Core.tagsOK370_4 Erdos23Certificate89H8Core.labelsOK370_4 Erdos23Certificate89H8Core.tagsOK370_6 Erdos23Certificate89H8Core.labelsOK370_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score370_0, Erdos23Certificate89H8Core.score370_1, Erdos23Certificate89H8Core.score370_2, Erdos23Certificate89H8Core.score370_3, Erdos23Certificate89H8Core.score370_4, Erdos23Certificate89H8Core.score370_5, Erdos23Certificate89H8Core.score370_6, Erdos23Certificate89H8Core.score370_7, Erdos23Certificate89H8Core.score370_8, Erdos23Certificate89H8Core.score370_9, Erdos23Certificate89H8Core.score370_10, Erdos23Certificate89H8Core.score370_11, Erdos23Certificate89H8Core.score370_12, Erdos23Certificate89H8Core.score370_13, Erdos23Certificate89H8Core.score370_14, Erdos23Certificate89H8Core.score370_15, Erdos23Certificate89H8Core.score370_16, Erdos23Certificate89H8Core.score370_17, Erdos23Certificate89H8Core.score370_18, Erdos23Certificate89H8Core.score370_19, Erdos23Certificate89H8Core.score370_20, Erdos23Certificate89H8Core.score370_21, Erdos23Certificate89H8Core.score370_22, Erdos23Certificate89H8Core.score370_23, Erdos23Certificate89H8Core.score370_24, Erdos23Certificate89H8Core.score370_25, Erdos23Certificate89H8Core.score370_26, Erdos23Certificate89H8Core.score370_27]
  decide +kernel

end Erdos23Certificate89H8
