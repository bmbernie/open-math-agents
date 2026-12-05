import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B97 : Matrix 8 := fromRows 8 #[134, 73, 81, 162, 36, 24, 6, 9]

def tags97_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK97_2 : checkFootprintTags B97 2 tags97_2 = true := by decide +kernel
theorem labelsOK97_2 : checkTagLabels models2 tags97_2 = true := by decide +kernel

def tags97_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (3, [7, 0, 3]), (1, [4, 5, 0]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (1, [3, 7, 2]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 7, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (1, [3, 7, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK97_3 : checkFootprintTags B97 3 tags97_3 = true := by decide +kernel
theorem labelsOK97_3 : checkTagLabels models3 tags97_3 = true := by decide +kernel

def tags97_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (30, [0, 3, 1, 7]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (3, [0, 1, 7, 4]), (3, [1, 0, 6, 5]), (3, [0, 1, 7, 5]), (13, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (13, [0, 7, 3, 2]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (3, [0, 2, 7, 5]), (13, [0, 2, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (3, [7, 0, 3, 4]), (1, [3, 5, 0, 6]), (13, [3, 7, 0, 5]), (3, [7, 0, 3, 6]), (1, [4, 5, 0, 6]), (12, [0, 4, 5, 7]), (1, [0, 7, 4, 6]), (1, [0, 7, 5, 6]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (3, [3, 1, 7, 2]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (3, [3, 1, 7, 4]), (13, [1, 3, 5, 6]), (11, [3, 1, 5, 7]), (13, [1, 3, 7, 6]), (12, [1, 4, 5, 6]), (1, [4, 5, 1, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (12, [2, 3, 7, 4]), (12, [2, 3, 5, 6]), (3, [3, 5, 7, 2]), (12, [2, 3, 7, 6]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (13, [3, 5, 4, 7]), (1, [3, 7, 4, 6]), (3, [3, 5, 7, 6]), (1, [4, 5, 6, 7])]
theorem tagsOK97_4 : checkFootprintTags B97 4 tags97_4 = true := by decide +kernel
theorem labelsOK97_4 : checkTagLabels models4 tags97_4 = true := by decide +kernel

def tags97_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (3298, [0, 3, 2, 4, 1, 7]), (3298, [1, 2, 3, 5, 0, 6]), (1182, [0, 3, 1, 7, 5, 2]), (3448, [0, 3, 6, 1, 2, 7]), (3298, [2, 1, 4, 5, 0, 6]), (1110, [0, 4, 2, 5, 1, 7]), (1197, [0, 2, 6, 1, 4, 7]), (94, [0, 6, 1, 2, 7, 5]), (1110, [1, 5, 3, 4, 0, 6]), (3298, [3, 0, 5, 4, 1, 7]), (94, [1, 7, 0, 3, 6, 4]), (1197, [1, 3, 7, 0, 5, 6]), (1185, [0, 1, 4, 5, 6, 7]), (1110, [2, 5, 4, 3, 0, 6]), (3440, [0, 3, 4, 5, 2, 7]), (1110, [2, 7, 0, 3, 4, 6]), (1196, [2, 3, 7, 0, 5, 6]), (1187, [2, 0, 4, 5, 7, 6]), (86, [5, 7, 3, 0, 4, 6]), (3440, [1, 2, 5, 4, 3, 6]), (1110, [3, 4, 5, 2, 1, 7]), (1196, [2, 3, 1, 6, 7, 4]), (1110, [3, 6, 1, 2, 5, 7]), (86, [4, 6, 2, 1, 5, 7]), (1187, [3, 1, 5, 4, 6, 7]), (1196, [2, 3, 5, 4, 7, 6])]
theorem tagsOK97_6 : checkFootprintTags B97 6 tags97_6 = true := by decide +kernel
theorem labelsOK97_6 : checkTagLabels models6 tags97_6 = true := by decide +kernel


theorem score97_0 : Erdos23Certificate89H8.block0 B97 = (-21796682915108344320000000000000) := by decide +kernel


theorem score97_1 : fastTagged1 B97 tags97_4 + 0 = (-27416267378538507340063405678080) := by decide +kernel


theorem score97_2 : Erdos23Certificate89H8.independentPairScore B97 + (tg3 B97 tags97_6 + 0) = (0) := by decide +kernel


theorem score97_3 : fastTagged4 B97 tags97_4 + 0 = (-168121971772627161775805753280) := by decide +kernel


theorem score97_4 : taggedBlock4 B97 tags97_6 = (0) := by decide +kernel


theorem score97_5 : Erdos23Certificate89H8.block5 B97 = (-76070158067312640000000000000) := by decide +kernel


theorem score97_6 : taggedBlock6 B97 tags97_6 = (18674708901471412464859785216000) := by decide +kernel


theorem score97_7 : taggedBlock7 B97 tags97_6 = (10565509827408590806913278656000) := by decide +kernel


theorem score97_8 : fastTagged15 B97 tags97_4 + 0 = (-4257217134139635148215057050880) := by decide +kernel


theorem score97_9 : taggedBlock9 B97 tags97_6 = (29122133483993235840000000000000) := by decide +kernel


theorem score97_10 : fastTagged21 B97 tags97_4 + 0 = (2166382244651612816809876008960) := by decide +kernel


theorem score97_11 : taggedBlock11 B97 tags97_6 = (22909440624357580865630593920000) := by decide +kernel


theorem score97_12 : taggedBlock12 B97 tags97_6 = (10747649302357547797629926976000) := by decide +kernel


theorem score97_13 : memoGram29 B97 tags97_3 + 0 = (-2156772180360713254030638777600) := by decide +kernel


theorem score97_14 : fastTagged30 B97 tags97_4 + 0 = (-2342986754480440075362611773440) := by decide +kernel


theorem score97_15 : fastTagged31 B97 tags97_4 + 0 = (4428283850105233649120926237440) := by decide +kernel


theorem score97_16 : taggedBlock16 B97 tags97_6 = (-1983789577351848873306756672000) := by decide +kernel


theorem score97_17 : memoGram37 B97 tags97_3 + 0 = (-15504444649660828382017832966400) := by decide +kernel


theorem score97_18 : taggedBlock18 B97 tags97_6 = (-4083165517649359680000000000000) := by decide +kernel


theorem score97_19 : fastTagged43 B97 tags97_4 + 0 = (5289786852838122135241248076800) := by decide +kernel


theorem score97_20 : taggedBlock20 B97 tags97_6 = (-5962116030744867840000000000000) := by decide +kernel


theorem score97_21 : memoGram48 B97 tags97_3 + 0 = (-1864729459322077702203465369600) := by decide +kernel


theorem score97_22 : quadFast49 B97 tags97_2 + 0 = (-7808872460115288857788874304000) := by decide +kernel


theorem score97_23 : taggedBlock23 B97 tags97_6 = (0) := by decide +kernel


theorem score97_24 : memoGram51 B97 tags97_2 + 0 = (-414476626308153853991802393600) := by decide +kernel


theorem score97_25 : Erdos23Certificate89H8.block25 B97 = (-9215077904320248576000000000000) := by decide +kernel


theorem score97_26 : taggedBlock26 B97 tags97_6 = (0) := by decide +kernel


theorem score97_27 : Erdos23Certificate89H8.compressedBlock27 B97 = (1023621021030263040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked97 : score (Erdos23Enumeration.matrix 8 0x1236113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B97 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B97 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B97 x y = Erdos23Certificate89H8Core.B97 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B97 symmetric Erdos23Certificate89H8Core.tags97_2  Erdos23Certificate89H8Core.tags97_3  Erdos23Certificate89H8Core.tags97_4  Erdos23Certificate89H8Core.tags97_6
    Erdos23Certificate89H8Core.tagsOK97_2 Erdos23Certificate89H8Core.labelsOK97_2 Erdos23Certificate89H8Core.tagsOK97_3 Erdos23Certificate89H8Core.labelsOK97_3 Erdos23Certificate89H8Core.tagsOK97_4 Erdos23Certificate89H8Core.labelsOK97_4 Erdos23Certificate89H8Core.tagsOK97_6 Erdos23Certificate89H8Core.labelsOK97_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score97_0, Erdos23Certificate89H8Core.score97_1, Erdos23Certificate89H8Core.score97_2, Erdos23Certificate89H8Core.score97_3, Erdos23Certificate89H8Core.score97_4, Erdos23Certificate89H8Core.score97_5, Erdos23Certificate89H8Core.score97_6, Erdos23Certificate89H8Core.score97_7, Erdos23Certificate89H8Core.score97_8, Erdos23Certificate89H8Core.score97_9, Erdos23Certificate89H8Core.score97_10, Erdos23Certificate89H8Core.score97_11, Erdos23Certificate89H8Core.score97_12, Erdos23Certificate89H8Core.score97_13, Erdos23Certificate89H8Core.score97_14, Erdos23Certificate89H8Core.score97_15, Erdos23Certificate89H8Core.score97_16, Erdos23Certificate89H8Core.score97_17, Erdos23Certificate89H8Core.score97_18, Erdos23Certificate89H8Core.score97_19, Erdos23Certificate89H8Core.score97_20, Erdos23Certificate89H8Core.score97_21, Erdos23Certificate89H8Core.score97_22, Erdos23Certificate89H8Core.score97_23, Erdos23Certificate89H8Core.score97_24, Erdos23Certificate89H8Core.score97_25, Erdos23Certificate89H8Core.score97_26, Erdos23Certificate89H8Core.score97_27]
  decide +kernel

end Erdos23Certificate89H8
