import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B399 : Matrix 8 := fromRows 8 #[166, 89, 89, 38, 38, 25, 134, 65]

def tags399_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK399_2 : checkFootprintTags B399 2 tags399_2 = true := by decide +kernel
theorem labelsOK399_2 : checkTagLabels models2 tags399_2 = true := by decide +kernel

def tags399_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (1, [0, 7, 3]), (3, [5, 0, 4]), (0, [0, 4, 6]), (1, [0, 7, 4]), (1, [0, 5, 6]), (3, [0, 5, 7]), (3, [7, 0, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (3, [6, 1, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (3, [6, 2, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK399_3 : checkFootprintTags B399 3 tags399_3 = true := by decide +kernel
theorem labelsOK399_3 : checkTagLabels models3 tags399_3 = true := by decide +kernel

def tags399_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (13, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (11, [0, 1, 5, 7]), (30, [0, 6, 1, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (13, [0, 2, 3, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 2, 6, 5]), (11, [0, 2, 5, 7]), (30, [0, 6, 2, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (1, [0, 7, 3, 4]), (3, [5, 0, 3, 6]), (13, [0, 5, 3, 7]), (3, [7, 0, 6, 3]), (3, [5, 0, 4, 6]), (13, [0, 5, 4, 7]), (3, [7, 0, 6, 4]), (13, [0, 7, 6, 5]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (11, [6, 1, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (3, [3, 1, 5, 7]), (13, [1, 6, 7, 3]), (13, [1, 4, 5, 6]), (3, [4, 1, 5, 7]), (13, [1, 6, 7, 4]), (3, [6, 1, 7, 5]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (13, [2, 3, 5, 6]), (3, [3, 2, 5, 7]), (13, [2, 6, 7, 3]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (13, [2, 6, 7, 4]), (3, [6, 2, 7, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (12, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK399_4 : checkFootprintTags B399 4 tags399_4 = true := by decide +kernel
theorem labelsOK399_4 : checkTagLabels models4 tags399_4 = true := by decide +kernel

def tags399_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (3302, [1, 2, 0, 7, 3, 4]), (3576, [0, 3, 6, 1, 2, 5]), (1246, [0, 3, 1, 2, 5, 7]), (3576, [0, 6, 3, 1, 2, 7]), (3576, [0, 4, 6, 1, 2, 5]), (1246, [0, 4, 1, 2, 5, 7]), (3576, [0, 6, 4, 1, 2, 7]), (1246, [0, 6, 1, 2, 7, 5]), (1246, [1, 5, 0, 3, 4, 6]), (3302, [1, 5, 0, 7, 3, 4]), (1118, [1, 7, 0, 6, 3, 4]), (3448, [0, 3, 6, 1, 7, 5]), (3448, [0, 4, 6, 1, 7, 5]), (1246, [2, 5, 0, 3, 4, 6]), (3302, [2, 5, 0, 7, 3, 4]), (1118, [2, 7, 0, 6, 3, 4]), (3448, [0, 3, 6, 2, 7, 5]), (3448, [0, 4, 6, 2, 7, 5]), (1110, [5, 7, 0, 6, 3, 4]), (3576, [1, 2, 5, 3, 4, 6]), (222, [3, 4, 1, 2, 5, 7]), (3302, [1, 2, 6, 7, 3, 4]), (1182, [3, 6, 1, 2, 7, 5]), (1182, [4, 6, 1, 2, 7, 5]), (3298, [1, 5, 6, 7, 3, 4]), (3298, [2, 5, 6, 7, 3, 4])]
theorem tagsOK399_6 : checkFootprintTags B399 6 tags399_6 = true := by decide +kernel
theorem labelsOK399_6 : checkTagLabels models6 tags399_6 = true := by decide +kernel


theorem score399_0 : Erdos23Certificate89H8.block0 B399 = (-60412853434001080320000000000000) := by decide +kernel


theorem score399_1 : fastTagged1 B399 tags399_4 + 0 = (776563625677073982392859540480) := by decide +kernel


theorem score399_2 : Erdos23Certificate89H8.independentPairScore B399 + (tg3 B399 tags399_6 + 0) = (0) := by decide +kernel


theorem score399_3 : fastTagged4 B399 tags399_4 + 0 = (-1007371962081791530633807157760) := by decide +kernel


theorem score399_4 : taggedBlock4 B399 tags399_6 = (-38907510884495823523816713312000) := by decide +kernel


theorem score399_5 : Erdos23Certificate89H8.block5 B399 = (-4257581007384714240000000000000) := by decide +kernel


theorem score399_6 : taggedBlock6 B399 tags399_6 = (117709387774987372458506108928000) := by decide +kernel


theorem score399_7 : taggedBlock7 B399 tags399_6 = (0) := by decide +kernel


theorem score399_8 : fastTagged15 B399 tags399_4 + 0 = (-40240253441565401829240021724800) := by decide +kernel


theorem score399_9 : taggedBlock9 B399 tags399_6 = (0) := by decide +kernel


theorem score399_10 : fastTagged21 B399 tags399_4 + 0 = (-7242858057183683254550614137600) := by decide +kernel


theorem score399_11 : taggedBlock11 B399 tags399_6 = (61387528715857683628253838720000) := by decide +kernel


theorem score399_12 : taggedBlock12 B399 tags399_6 = (70348197169077347520000000000000) := by decide +kernel


theorem score399_13 : fastTagged29 B399 tags399_3 + 0 = (844114857270114200410409616000) := by decide +kernel


theorem score399_14 : fastTagged30 B399 tags399_4 + 0 = (2478243094885178768725699968000) := by decide +kernel


theorem score399_15 : fastTagged31 B399 tags399_4 + 0 = (-743335551674402040855939567360) := by decide +kernel


theorem score399_16 : taggedBlock16 B399 tags399_6 = (95498570351479680000000000000) := by decide +kernel


theorem score399_17 : fastTagged37 B399 tags399_3 + 0 = (-10605414281059952996166638467200) := by decide +kernel


theorem score399_18 : taggedBlock18 B399 tags399_6 = (-48474019861640354902907492352000) := by decide +kernel


theorem score399_19 : fastTagged43 B399 tags399_4 + 0 = (-475690115876648202820488844800) := by decide +kernel


theorem score399_20 : taggedBlock20 B399 tags399_6 = (-6792255109098264960000000000000) := by decide +kernel


theorem score399_21 : fastTagged48 B399 tags399_3 + 0 = (7484903052154203262957055347200) := by decide +kernel


theorem score399_22 : fastTagged49 B399 tags399_2 + 0 = (-8292964983685634053283549760000) := by decide +kernel


theorem score399_23 : taggedBlock23 B399 tags399_6 = (510303977034888960000000000000) := by decide +kernel


theorem score399_24 : fastTagged51 B399 tags399_2 + 0 = (-2834730221642988143404521715200) := by decide +kernel


theorem score399_25 : Erdos23Certificate89H8.block25 B399 = (-31554206786091306240000000000000) := by decide +kernel


theorem score399_26 : taggedBlock26 B399 tags399_6 = (0) := by decide +kernel


theorem score399_27 : Erdos23Certificate89H8.compressedBlock27 B399 = (103882331342180160000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked399 : score (Erdos23Enumeration.matrix 8 0x82365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B399 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B399 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B399 x y = Erdos23Certificate89H8Core.B399 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B399 symmetric Erdos23Certificate89H8Core.tags399_2  Erdos23Certificate89H8Core.tags399_3  Erdos23Certificate89H8Core.tags399_4  Erdos23Certificate89H8Core.tags399_6
    Erdos23Certificate89H8Core.tagsOK399_2 Erdos23Certificate89H8Core.labelsOK399_2 Erdos23Certificate89H8Core.tagsOK399_3 Erdos23Certificate89H8Core.labelsOK399_3 Erdos23Certificate89H8Core.tagsOK399_4 Erdos23Certificate89H8Core.labelsOK399_4 Erdos23Certificate89H8Core.tagsOK399_6 Erdos23Certificate89H8Core.labelsOK399_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score399_0, Erdos23Certificate89H8Core.score399_1, Erdos23Certificate89H8Core.score399_2, Erdos23Certificate89H8Core.score399_3, Erdos23Certificate89H8Core.score399_4, Erdos23Certificate89H8Core.score399_5, Erdos23Certificate89H8Core.score399_6, Erdos23Certificate89H8Core.score399_7, Erdos23Certificate89H8Core.score399_8, Erdos23Certificate89H8Core.score399_9, Erdos23Certificate89H8Core.score399_10, Erdos23Certificate89H8Core.score399_11, Erdos23Certificate89H8Core.score399_12, Erdos23Certificate89H8Core.score399_13, Erdos23Certificate89H8Core.score399_14, Erdos23Certificate89H8Core.score399_15, Erdos23Certificate89H8Core.score399_16, Erdos23Certificate89H8Core.score399_17, Erdos23Certificate89H8Core.score399_18, Erdos23Certificate89H8Core.score399_19, Erdos23Certificate89H8Core.score399_20, Erdos23Certificate89H8Core.score399_21, Erdos23Certificate89H8Core.score399_22, Erdos23Certificate89H8Core.score399_23, Erdos23Certificate89H8Core.score399_24, Erdos23Certificate89H8Core.score399_25, Erdos23Certificate89H8Core.score399_26, Erdos23Certificate89H8Core.score399_27]
  decide +kernel

end Erdos23Certificate89H8
