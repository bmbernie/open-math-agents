import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B340 : Matrix 8 := fromRows 8 #[134, 121, 121, 134, 6, 6, 6, 9]

def tags340_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK340_2 : checkFootprintTags B340 2 tags340_2 = true := by decide +kernel
theorem labelsOK340_2 : checkTagLabels models2 tags340_2 = true := by decide +kernel

def tags340_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (3, [7, 0, 3]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (1, [0, 7, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK340_3 : checkFootprintTags B340 3 tags340_3 = true := by decide +kernel
theorem labelsOK340_3 : checkTagLabels models3 tags340_3 = true := by decide +kernel

def tags340_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (30, [0, 3, 1, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (13, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (13, [0, 1, 5, 7]), (13, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (30, [0, 3, 2, 7]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (11, [2, 0, 5, 6]), (13, [0, 2, 5, 7]), (13, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (3, [7, 0, 3, 4]), (0, [0, 3, 5, 6]), (3, [7, 0, 3, 5]), (3, [7, 0, 3, 6]), (0, [0, 4, 5, 6]), (1, [0, 7, 4, 5]), (1, [0, 7, 4, 6]), (1, [0, 7, 5, 6]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (30, [1, 2, 3, 6]), (11, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (30, [1, 2, 5, 6]), (3, [5, 1, 2, 7]), (3, [6, 1, 2, 7]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (13, [1, 3, 7, 4]), (11, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (13, [1, 3, 7, 6]), (11, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (3, [1, 4, 6, 7]), (3, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (11, [2, 3, 4, 6]), (13, [2, 3, 7, 4]), (11, [2, 3, 5, 6]), (13, [2, 3, 7, 5]), (13, [2, 3, 7, 6]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (1, [3, 7, 4, 5]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK340_4 : checkFootprintTags B340 4 tags340_4 = true := by decide +kernel
theorem labelsOK340_4 : checkTagLabels models4 tags340_4 = true := by decide +kernel

def tags340_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3294, [1, 2, 0, 3, 4, 6]), (3576, [0, 3, 4, 1, 2, 7]), (3294, [1, 2, 0, 3, 5, 6]), (3576, [0, 3, 5, 1, 2, 7]), (3576, [0, 3, 6, 1, 2, 7]), (3294, [1, 2, 0, 4, 5, 6]), (3302, [1, 2, 0, 7, 4, 5]), (3302, [1, 2, 0, 7, 4, 6]), (3302, [1, 2, 0, 7, 5, 6]), (1099, [1, 0, 3, 4, 5, 6]), (1118, [1, 7, 0, 3, 4, 5]), (1118, [1, 7, 0, 3, 4, 6]), (1118, [1, 7, 0, 3, 5, 6]), (1101, [1, 0, 7, 4, 5, 6]), (1099, [2, 0, 3, 4, 5, 6]), (1118, [2, 7, 0, 3, 4, 5]), (1118, [2, 7, 0, 3, 4, 6]), (1118, [2, 7, 0, 3, 5, 6]), (1101, [2, 0, 7, 4, 5, 6]), (3, [7, 0, 3, 4, 5, 6]), (3294, [1, 2, 3, 4, 5, 6]), (3302, [1, 2, 3, 7, 4, 5]), (3302, [1, 2, 3, 7, 4, 6]), (3302, [1, 2, 3, 7, 5, 6]), (222, [1, 2, 4, 5, 6, 7]), (1101, [1, 3, 7, 4, 5, 6]), (1101, [2, 3, 7, 4, 5, 6])]
theorem tagsOK340_6 : checkFootprintTags B340 6 tags340_6 = true := by decide +kernel
theorem labelsOK340_6 : checkTagLabels models6 tags340_6 = true := by decide +kernel


theorem score340_0 : Erdos23Certificate89H8.block0 B340 = (-47540796594370168320000000000000) := by decide +kernel


theorem score340_1 : fastTagged1 B340 tags340_4 + 0 = (0) := by decide +kernel


theorem score340_2 : Erdos23Certificate89H8.independentPairScore B340 + (tg3 B340 tags340_6 + 0) = (0) := by decide +kernel


theorem score340_3 : fastTagged4 B340 tags340_4 + 0 = (2486790196683306358375369903680) := by decide +kernel


theorem score340_4 : taggedBlock4 B340 tags340_6 = (24471193581477816991997522112000) := by decide +kernel


theorem score340_5 : Erdos23Certificate89H8.block5 B340 = (-2933357643621377280000000000000) := by decide +kernel


theorem score340_6 : taggedBlock6 B340 tags340_6 = (-6336753532626366716517826560000) := by decide +kernel


theorem score340_7 : taggedBlock7 B340 tags340_6 = (0) := by decide +kernel


theorem score340_8 : fastTagged15 B340 tags340_4 + 0 = (-9368845280108734716402009361920) := by decide +kernel


theorem score340_9 : taggedBlock9 B340 tags340_6 = (0) := by decide +kernel


theorem score340_10 : fastTagged21 B340 tags340_4 + 0 = (11563527076667352722330217123840) := by decide +kernel


theorem score340_11 : taggedBlock11 B340 tags340_6 = (0) := by decide +kernel


theorem score340_12 : taggedBlock12 B340 tags340_6 = (-47339234153935637760000000000000) := by decide +kernel


theorem score340_13 : fastTagged29 B340 tags340_3 + 0 = (-4723658356120545314063278195200) := by decide +kernel


theorem score340_14 : fastTagged30 B340 tags340_4 + 0 = (8714702451945894519006996572160) := by decide +kernel


theorem score340_15 : fastTagged31 B340 tags340_4 + 0 = (193644071916145880110751577600) := by decide +kernel


theorem score340_16 : taggedBlock16 B340 tags340_6 = (0) := by decide +kernel


theorem score340_17 : fastTagged37 B340 tags340_3 + 0 = (-2842615930453956106662474662400) := by decide +kernel


theorem score340_18 : taggedBlock18 B340 tags340_6 = (0) := by decide +kernel


theorem score340_19 : fastTagged43 B340 tags340_4 + 0 = (32772849114250011194586169482240) := by decide +kernel


theorem score340_20 : taggedBlock20 B340 tags340_6 = (17840858607279227520000000000000) := by decide +kernel


theorem score340_21 : fastTagged48 B340 tags340_3 + 0 = (19854032854491468758970097545600) := by decide +kernel


theorem score340_22 : fastTagged49 B340 tags340_2 + 0 = (820848161850808220662401792000) := by decide +kernel


theorem score340_23 : taggedBlock23 B340 tags340_6 = (-6779752837749239040000000000000) := by decide +kernel


theorem score340_24 : fastTagged51 B340 tags340_2 + 0 = (-1092149534751116100507482572800) := by decide +kernel


theorem score340_25 : Erdos23Certificate89H8.block25 B340 = (9323853534667736064000000000000) := by decide +kernel


theorem score340_26 : taggedBlock26 B340 tags340_6 = (2204332396773091200000000000000) := by decide +kernel


theorem score340_27 : Erdos23Certificate89H8.compressedBlock27 B340 = (-1407297924245283840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked340 : score (Erdos23Enumeration.matrix 8 0x12319b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B340 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B340 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B340 x y = Erdos23Certificate89H8Core.B340 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B340 symmetric Erdos23Certificate89H8Core.tags340_2  Erdos23Certificate89H8Core.tags340_3  Erdos23Certificate89H8Core.tags340_4  Erdos23Certificate89H8Core.tags340_6
    Erdos23Certificate89H8Core.tagsOK340_2 Erdos23Certificate89H8Core.labelsOK340_2 Erdos23Certificate89H8Core.tagsOK340_3 Erdos23Certificate89H8Core.labelsOK340_3 Erdos23Certificate89H8Core.tagsOK340_4 Erdos23Certificate89H8Core.labelsOK340_4 Erdos23Certificate89H8Core.tagsOK340_6 Erdos23Certificate89H8Core.labelsOK340_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score340_0, Erdos23Certificate89H8Core.score340_1, Erdos23Certificate89H8Core.score340_2, Erdos23Certificate89H8Core.score340_3, Erdos23Certificate89H8Core.score340_4, Erdos23Certificate89H8Core.score340_5, Erdos23Certificate89H8Core.score340_6, Erdos23Certificate89H8Core.score340_7, Erdos23Certificate89H8Core.score340_8, Erdos23Certificate89H8Core.score340_9, Erdos23Certificate89H8Core.score340_10, Erdos23Certificate89H8Core.score340_11, Erdos23Certificate89H8Core.score340_12, Erdos23Certificate89H8Core.score340_13, Erdos23Certificate89H8Core.score340_14, Erdos23Certificate89H8Core.score340_15, Erdos23Certificate89H8Core.score340_16, Erdos23Certificate89H8Core.score340_17, Erdos23Certificate89H8Core.score340_18, Erdos23Certificate89H8Core.score340_19, Erdos23Certificate89H8Core.score340_20, Erdos23Certificate89H8Core.score340_21, Erdos23Certificate89H8Core.score340_22, Erdos23Certificate89H8Core.score340_23, Erdos23Certificate89H8Core.score340_24, Erdos23Certificate89H8Core.score340_25, Erdos23Certificate89H8Core.score340_26, Erdos23Certificate89H8Core.score340_27]
  decide +kernel

end Erdos23Certificate89H8
