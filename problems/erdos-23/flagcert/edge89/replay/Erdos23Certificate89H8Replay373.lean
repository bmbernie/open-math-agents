import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B373 : Matrix 8 := fromRows 8 #[102, 25, 25, 38, 198, 137, 17, 48]

def tags373_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (1, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK373_2 : checkFootprintTags B373 2 tags373_2 = true := by decide +kernel
theorem labelsOK373_2 : checkTagLabels models2 tags373_2 = true := by decide +kernel

def tags373_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (3, [6, 0, 4]), (1, [4, 7, 0]), (3, [0, 5, 6]), (3, [5, 0, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (3, [4, 1, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (3, [4, 2, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (1, [4, 7, 3]), (1, [3, 5, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (3, [7, 4, 5]), (3, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK373_3 : checkFootprintTags B373 3 tags373_3 = true := by decide +kernel
theorem labelsOK373_3 : checkTagLabels models3 tags373_3 = true := by decide +kernel

def tags373_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (13, [1, 4, 7, 0]), (11, [0, 1, 5, 6]), (13, [0, 5, 7, 1]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (13, [2, 4, 7, 0]), (11, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (1, [4, 7, 0, 3]), (13, [0, 5, 3, 6]), (11, [5, 0, 3, 7]), (1, [0, 6, 3, 7]), (13, [0, 6, 4, 5]), (13, [5, 7, 4, 0]), (13, [4, 6, 0, 7]), (13, [0, 5, 7, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (13, [1, 4, 7, 3]), (3, [3, 1, 5, 6]), (13, [3, 5, 7, 1]), (1, [1, 3, 6, 7]), (3, [4, 1, 6, 5]), (13, [4, 7, 5, 1]), (11, [4, 1, 6, 7]), (1, [5, 7, 1, 6]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (13, [2, 4, 7, 3]), (3, [3, 2, 5, 6]), (13, [3, 5, 7, 2]), (1, [2, 3, 6, 7]), (3, [4, 2, 6, 5]), (13, [4, 7, 5, 2]), (11, [4, 2, 6, 7]), (1, [5, 7, 2, 6]), (12, [3, 4, 6, 5]), (13, [5, 7, 4, 3]), (3, [4, 6, 7, 3]), (3, [5, 3, 7, 6]), (13, [4, 7, 5, 6])]
theorem tagsOK373_4 : checkFootprintTags B373 4 tags373_4 = true := by decide +kernel
theorem labelsOK373_4 : checkTagLabels models4 tags373_4 = true := by decide +kernel

def tags373_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (3302, [1, 2, 4, 7, 0, 3]), (1246, [0, 3, 1, 2, 5, 6]), (3302, [0, 3, 5, 7, 1, 2]), (94, [0, 3, 1, 2, 6, 7]), (1246, [0, 4, 1, 2, 6, 5]), (3308, [0, 4, 7, 5, 1, 2]), (1246, [4, 0, 1, 2, 6, 7]), (1101, [0, 5, 7, 1, 2, 6]), (3448, [0, 3, 4, 1, 6, 5]), (3308, [1, 5, 7, 4, 0, 3]), (1197, [1, 4, 6, 0, 7, 3]), (1197, [0, 5, 3, 1, 7, 6]), (3308, [0, 4, 7, 5, 1, 6]), (3448, [0, 3, 4, 2, 6, 5]), (3308, [2, 5, 7, 4, 0, 3]), (1197, [2, 4, 6, 0, 7, 3]), (1197, [0, 5, 3, 2, 7, 6]), (3308, [0, 4, 7, 5, 2, 6]), (1260, [5, 4, 6, 0, 7, 3]), (1182, [3, 4, 1, 2, 6, 5]), (3308, [3, 4, 7, 5, 1, 2]), (1118, [4, 3, 1, 2, 6, 7]), (77, [3, 5, 7, 1, 2, 6]), (1101, [4, 7, 5, 1, 2, 6]), (1260, [4, 3, 5, 7, 1, 6]), (1260, [4, 3, 5, 7, 2, 6])]
theorem tagsOK373_6 : checkFootprintTags B373 6 tags373_6 = true := by decide +kernel
theorem labelsOK373_6 : checkTagLabels models6 tags373_6 = true := by decide +kernel


theorem score373_0 : Erdos23Certificate89H8.block0 B373 = (-47540796594370168320000000000000) := by decide +kernel


theorem score373_1 : fastTagged1 B373 tags373_4 + 0 = (-632959246755183382742163012480) := by decide +kernel


theorem score373_2 : Erdos23Certificate89H8.independentPairScore B373 + (tg3 B373 tags373_6 + 0) = (0) := by decide +kernel


theorem score373_3 : fastTagged4 B373 tags373_4 + 0 = (-254720667087414299865988762560) := by decide +kernel


theorem score373_4 : taggedBlock4 B373 tags373_6 = (17672514323297740965904817664000) := by decide +kernel


theorem score373_5 : Erdos23Certificate89H8.block5 B373 = (1577810122690919040000000000000) := by decide +kernel


theorem score373_6 : taggedBlock6 B373 tags373_6 = (35827416292718012857521758208000) := by decide +kernel


theorem score373_7 : taggedBlock7 B373 tags373_6 = (0) := by decide +kernel


theorem score373_8 : fastTagged15 B373 tags373_4 + 0 = (16068501781327162464718511502720) := by decide +kernel


theorem score373_9 : taggedBlock9 B373 tags373_6 = (3114474272538330240000000000000) := by decide +kernel


theorem score373_10 : fastTagged21 B373 tags373_4 + 0 = (11538371872209747749035419912960) := by decide +kernel


theorem score373_11 : taggedBlock11 B373 tags373_6 = (-68204879378254080000000000000) := by decide +kernel


theorem score373_12 : taggedBlock12 B373 tags373_6 = (-20512764213283964160000000000000) := by decide +kernel


theorem score373_13 : fastTagged29 B373 tags373_3 + 0 = (1062194967975376643873353257600) := by decide +kernel


theorem score373_14 : fastTagged30 B373 tags373_4 + 0 = (231907413472671664944931841280) := by decide +kernel


theorem score373_15 : fastTagged31 B373 tags373_4 + 0 = (2627091520832587163830736257920) := by decide +kernel


theorem score373_16 : taggedBlock16 B373 tags373_6 = (-170277414007155840000000000000) := by decide +kernel


theorem score373_17 : fastTagged37 B373 tags373_3 + 0 = (3326537720787334065595873382400) := by decide +kernel


theorem score373_18 : taggedBlock18 B373 tags373_6 = (16807630989641184000000000000000) := by decide +kernel


theorem score373_19 : fastTagged43 B373 tags373_4 + 0 = (1339832467118826202675046826240) := by decide +kernel


theorem score373_20 : taggedBlock20 B373 tags373_6 = (-4996770463882169280000000000000) := by decide +kernel


theorem score373_21 : fastTagged48 B373 tags373_3 + 0 = (-1562056159683636874694251584000) := by decide +kernel


theorem score373_22 : fastTagged49 B373 tags373_2 + 0 = (-2773798549815496524342702912000) := by decide +kernel


theorem score373_23 : taggedBlock23 B373 tags373_6 = (-783681107589293760000000000000) := by decide +kernel


theorem score373_24 : fastTagged51 B373 tags373_2 + 0 = (1210703849229383413367512896000) := by decide +kernel


theorem score373_25 : Erdos23Certificate89H8.block25 B373 = (-10970525933164651392000000000000) := by decide +kernel


theorem score373_26 : taggedBlock26 B373 tags373_6 = (0) := by decide +kernel


theorem score373_27 : Erdos23Certificate89H8.compressedBlock27 B373 = (-22244172272165067840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked373 : score (Erdos23Enumeration.matrix 8 0x608a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B373 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B373 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B373 x y = Erdos23Certificate89H8Core.B373 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B373 symmetric Erdos23Certificate89H8Core.tags373_2  Erdos23Certificate89H8Core.tags373_3  Erdos23Certificate89H8Core.tags373_4  Erdos23Certificate89H8Core.tags373_6
    Erdos23Certificate89H8Core.tagsOK373_2 Erdos23Certificate89H8Core.labelsOK373_2 Erdos23Certificate89H8Core.tagsOK373_3 Erdos23Certificate89H8Core.labelsOK373_3 Erdos23Certificate89H8Core.tagsOK373_4 Erdos23Certificate89H8Core.labelsOK373_4 Erdos23Certificate89H8Core.tagsOK373_6 Erdos23Certificate89H8Core.labelsOK373_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score373_0, Erdos23Certificate89H8Core.score373_1, Erdos23Certificate89H8Core.score373_2, Erdos23Certificate89H8Core.score373_3, Erdos23Certificate89H8Core.score373_4, Erdos23Certificate89H8Core.score373_5, Erdos23Certificate89H8Core.score373_6, Erdos23Certificate89H8Core.score373_7, Erdos23Certificate89H8Core.score373_8, Erdos23Certificate89H8Core.score373_9, Erdos23Certificate89H8Core.score373_10, Erdos23Certificate89H8Core.score373_11, Erdos23Certificate89H8Core.score373_12, Erdos23Certificate89H8Core.score373_13, Erdos23Certificate89H8Core.score373_14, Erdos23Certificate89H8Core.score373_15, Erdos23Certificate89H8Core.score373_16, Erdos23Certificate89H8Core.score373_17, Erdos23Certificate89H8Core.score373_18, Erdos23Certificate89H8Core.score373_19, Erdos23Certificate89H8Core.score373_20, Erdos23Certificate89H8Core.score373_21, Erdos23Certificate89H8Core.score373_22, Erdos23Certificate89H8Core.score373_23, Erdos23Certificate89H8Core.score373_24, Erdos23Certificate89H8Core.score373_25, Erdos23Certificate89H8Core.score373_26, Erdos23Certificate89H8Core.score373_27]
  decide +kernel

end Erdos23Certificate89H8
