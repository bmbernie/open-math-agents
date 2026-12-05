import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B353 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 6, 9, 128, 64]

def tags353_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK353_2 : checkFootprintTags B353 2 tags353_2 = true := by decide +kernel
theorem labelsOK353_2 : checkTagLabels models2 tags353_2 = true := by decide +kernel

def tags353_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (1, [3, 5, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK353_3 : checkFootprintTags B353 3 tags353_3 = true := by decide +kernel
theorem labelsOK353_3 : checkTagLabels models3 tags353_3 = true := by decide +kernel

def tags353_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (12, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (12, [0, 6, 7, 2]), (3, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (1, [6, 7, 0, 3]), (1, [0, 5, 4, 6]), (1, [0, 5, 4, 7]), (1, [6, 7, 0, 4]), (12, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (13, [1, 3, 5, 4]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (12, [1, 6, 7, 3]), (1, [1, 4, 5, 6]), (1, [1, 4, 5, 7]), (12, [1, 6, 7, 4]), (1, [6, 7, 1, 5]), (13, [2, 3, 5, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (12, [2, 6, 7, 3]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (1, [6, 7, 2, 5]), (1, [3, 5, 4, 6]), (1, [3, 5, 4, 7]), (1, [6, 7, 3, 4]), (12, [3, 6, 7, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK353_4 : checkFootprintTags B353 4 tags353_4 = true := by decide +kernel
theorem labelsOK353_4 : checkTagLabels models4 tags353_4 = true := by decide +kernel

def tags353_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (222, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (3296, [0, 3, 6, 7, 1, 2]), (94, [0, 4, 1, 2, 5, 6]), (94, [0, 4, 1, 2, 5, 7]), (3296, [0, 4, 6, 7, 1, 2]), (1100, [0, 6, 7, 1, 2, 5]), (94, [1, 5, 0, 3, 4, 6]), (94, [1, 5, 0, 3, 4, 7]), (1100, [1, 6, 7, 0, 3, 4]), (3296, [0, 3, 6, 7, 1, 5]), (1185, [0, 1, 6, 7, 4, 5]), (94, [2, 5, 0, 3, 4, 6]), (94, [2, 5, 0, 3, 4, 7]), (1100, [2, 6, 7, 0, 3, 4]), (3296, [0, 3, 6, 7, 2, 5]), (1185, [0, 2, 6, 7, 4, 5]), (76, [5, 6, 7, 0, 3, 4]), (94, [3, 4, 1, 2, 5, 6]), (94, [3, 4, 1, 2, 5, 7]), (3296, [1, 2, 6, 7, 3, 4]), (1100, [3, 6, 7, 1, 2, 5]), (76, [4, 6, 7, 1, 2, 5]), (1185, [1, 3, 6, 7, 5, 4]), (1185, [2, 3, 6, 7, 5, 4])]
theorem tagsOK353_6 : checkFootprintTags B353 6 tags353_6 = true := by decide +kernel
theorem labelsOK353_6 : checkTagLabels models6 tags353_6 = true := by decide +kernel


theorem score353_0 : Erdos23Certificate89H8.block0 B353 = (-8924626075477432320000000000000) := by decide +kernel


theorem score353_1 : fastTagged1 B353 tags353_4 + 0 = (3188548512284244662918192002560) := by decide +kernel


theorem score353_2 : Erdos23Certificate89H8.independentPairScore B353 + (tg3 B353 tags353_6 + 0) = (0) := by decide +kernel


theorem score353_3 : fastTagged4 B353 tags353_4 + 0 = (487996909024058794632508346880) := by decide +kernel


theorem score353_4 : taggedBlock4 B353 tags353_6 = (59097625568191310894109417024000) := by decide +kernel


theorem score353_5 : Erdos23Certificate89H8.block5 B353 = (-282523940970163200000000000000) := by decide +kernel


theorem score353_6 : taggedBlock6 B353 tags353_6 = (12657778386664458591144437760000) := by decide +kernel


theorem score353_7 : taggedBlock7 B353 tags353_6 = (0) := by decide +kernel


theorem score353_8 : fastTagged15 B353 tags353_4 + 0 = (-1229630259521102247316101242880) := by decide +kernel


theorem score353_9 : taggedBlock9 B353 tags353_6 = (0) := by decide +kernel


theorem score353_10 : fastTagged21 B353 tags353_4 + 0 = (1618840481425459913923618821120) := by decide +kernel


theorem score353_11 : taggedBlock11 B353 tags353_6 = (0) := by decide +kernel


theorem score353_12 : taggedBlock12 B353 tags353_6 = (0) := by decide +kernel


theorem score353_13 : fastTagged29 B353 tags353_3 + 0 = (347301608468374917832491878400) := by decide +kernel


theorem score353_14 : fastTagged30 B353 tags353_4 + 0 = (-3544696306491260473441291898880) := by decide +kernel


theorem score353_15 : fastTagged31 B353 tags353_4 + 0 = (11635289445602399976168201062400) := by decide +kernel


theorem score353_16 : taggedBlock16 B353 tags353_6 = (-25089169457376835604961108480000) := by decide +kernel


theorem score353_17 : fastTagged37 B353 tags353_3 + 0 = (-34572221043776164475213260435200) := by decide +kernel


theorem score353_18 : taggedBlock18 B353 tags353_6 = (0) := by decide +kernel


theorem score353_19 : fastTagged43 B353 tags353_4 + 0 = (8877450519810464983941558919680) := by decide +kernel


theorem score353_20 : taggedBlock20 B353 tags353_6 = (-34411885579042836480000000000000) := by decide +kernel


theorem score353_21 : fastTagged48 B353 tags353_3 + 0 = (985253439372272704728680678400) := by decide +kernel


theorem score353_22 : fastTagged49 B353 tags353_2 + 0 = (-3265484709469008042522164736000) := by decide +kernel


theorem score353_23 : taggedBlock23 B353 tags353_6 = (0) := by decide +kernel


theorem score353_24 : fastTagged51 B353 tags353_2 + 0 = (1074592411470842164932757017600) := by decide +kernel


theorem score353_25 : Erdos23Certificate89H8.block25 B353 = (10015865014789751040000000000000) := by decide +kernel


theorem score353_26 : taggedBlock26 B353 tags353_6 = (0) := by decide +kernel


theorem score353_27 : Erdos23Certificate89H8.compressedBlock27 B353 = (1226318252917443840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked353 : score (Erdos23Enumeration.matrix 8 0x80025b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B353 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B353 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B353 x y = Erdos23Certificate89H8Core.B353 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B353 symmetric Erdos23Certificate89H8Core.tags353_2  Erdos23Certificate89H8Core.tags353_3  Erdos23Certificate89H8Core.tags353_4  Erdos23Certificate89H8Core.tags353_6
    Erdos23Certificate89H8Core.tagsOK353_2 Erdos23Certificate89H8Core.labelsOK353_2 Erdos23Certificate89H8Core.tagsOK353_3 Erdos23Certificate89H8Core.labelsOK353_3 Erdos23Certificate89H8Core.tagsOK353_4 Erdos23Certificate89H8Core.labelsOK353_4 Erdos23Certificate89H8Core.tagsOK353_6 Erdos23Certificate89H8Core.labelsOK353_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score353_0, Erdos23Certificate89H8Core.score353_1, Erdos23Certificate89H8Core.score353_2, Erdos23Certificate89H8Core.score353_3, Erdos23Certificate89H8Core.score353_4, Erdos23Certificate89H8Core.score353_5, Erdos23Certificate89H8Core.score353_6, Erdos23Certificate89H8Core.score353_7, Erdos23Certificate89H8Core.score353_8, Erdos23Certificate89H8Core.score353_9, Erdos23Certificate89H8Core.score353_10, Erdos23Certificate89H8Core.score353_11, Erdos23Certificate89H8Core.score353_12, Erdos23Certificate89H8Core.score353_13, Erdos23Certificate89H8Core.score353_14, Erdos23Certificate89H8Core.score353_15, Erdos23Certificate89H8Core.score353_16, Erdos23Certificate89H8Core.score353_17, Erdos23Certificate89H8Core.score353_18, Erdos23Certificate89H8Core.score353_19, Erdos23Certificate89H8Core.score353_20, Erdos23Certificate89H8Core.score353_21, Erdos23Certificate89H8Core.score353_22, Erdos23Certificate89H8Core.score353_23, Erdos23Certificate89H8Core.score353_24, Erdos23Certificate89H8Core.score353_25, Erdos23Certificate89H8Core.score353_26, Erdos23Certificate89H8Core.score353_27]
  decide +kernel

end Erdos23Certificate89H8
