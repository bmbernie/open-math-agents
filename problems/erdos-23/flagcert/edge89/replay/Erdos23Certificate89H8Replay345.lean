import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B345 : Matrix 8 := fromRows 8 #[70, 57, 57, 70, 134, 6, 9, 16]

def tags345_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK345_2 : checkFootprintTags B345 2 tags345_2 = true := by decide +kernel
theorem labelsOK345_2 : checkTagLabels models2 tags345_2 = true := by decide +kernel

def tags345_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [4, 7, 0]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (3, [4, 1, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [4, 7, 3]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (1, [4, 7, 5]), (1, [4, 7, 6]), (0, [5, 6, 7])]
theorem tagsOK345_3 : checkFootprintTags B345 3 tags345_3 = true := by decide +kernel
theorem labelsOK345_3 : checkTagLabels models3 tags345_3 = true := by decide +kernel

def tags345_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (13, [1, 4, 7, 0]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [2, 4, 7, 0]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (1, [4, 7, 0, 3]), (3, [6, 0, 3, 5]), (0, [0, 3, 5, 7]), (3, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (1, [4, 7, 0, 5]), (12, [0, 4, 7, 6]), (1, [0, 6, 5, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (13, [1, 4, 7, 3]), (13, [1, 3, 6, 5]), (3, [1, 3, 5, 7]), (3, [3, 1, 6, 7]), (3, [1, 4, 5, 6]), (13, [1, 4, 7, 5]), (3, [4, 1, 7, 6]), (1, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (13, [2, 4, 7, 3]), (13, [2, 3, 6, 5]), (3, [2, 3, 5, 7]), (3, [3, 2, 6, 7]), (3, [2, 4, 5, 6]), (13, [2, 4, 7, 5]), (3, [4, 2, 7, 6]), (1, [2, 5, 6, 7]), (1, [3, 6, 4, 5]), (1, [4, 7, 3, 5]), (12, [3, 4, 7, 6]), (1, [3, 6, 5, 7]), (1, [4, 7, 5, 6])]
theorem tagsOK345_4 : checkFootprintTags B345 4 tags345_4 = true := by decide +kernel
theorem labelsOK345_4 : checkTagLabels models4 tags345_4 = true := by decide +kernel

def tags345_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (3302, [1, 2, 4, 7, 0, 3]), (3576, [0, 3, 5, 1, 2, 6]), (222, [1, 2, 0, 3, 5, 7]), (222, [0, 3, 1, 2, 6, 7]), (3302, [1, 2, 0, 6, 4, 5]), (3302, [1, 2, 4, 7, 0, 5]), (1182, [0, 4, 1, 2, 7, 6]), (94, [0, 5, 1, 2, 6, 7]), (1118, [1, 6, 0, 3, 4, 5]), (1101, [1, 4, 7, 0, 3, 5]), (3298, [1, 6, 4, 7, 0, 3]), (94, [1, 6, 0, 3, 5, 7]), (1187, [1, 0, 4, 7, 6, 5]), (1118, [2, 6, 0, 3, 4, 5]), (1101, [2, 4, 7, 0, 3, 5]), (3298, [2, 6, 4, 7, 0, 3]), (94, [2, 6, 0, 3, 5, 7]), (1187, [2, 0, 4, 7, 6, 5]), (76, [6, 4, 7, 0, 3, 5]), (3302, [1, 2, 3, 6, 4, 5]), (3302, [1, 2, 4, 7, 3, 5]), (1182, [3, 4, 1, 2, 7, 6]), (94, [3, 5, 1, 2, 6, 7]), (94, [4, 5, 1, 2, 7, 6]), (1187, [1, 3, 4, 7, 6, 5]), (1187, [2, 3, 4, 7, 6, 5])]
theorem tagsOK345_6 : checkFootprintTags B345 6 tags345_6 = true := by decide +kernel
theorem labelsOK345_6 : checkTagLabels models6 tags345_6 = true := by decide +kernel


theorem score345_0 : Erdos23Certificate89H8.block0 B345 = (-34668739754739256320000000000000) := by decide +kernel


theorem score345_1 : fastTagged1 B345 tags345_4 + 0 = (5486302720865303395315231201920) := by decide +kernel


theorem score345_2 : Erdos23Certificate89H8.independentPairScore B345 + (tg3 B345 tags345_6 + 0) = (0) := by decide +kernel


theorem score345_3 : fastTagged4 B345 tags345_4 + 0 = (1058026828589490814198821969600) := by decide +kernel


theorem score345_4 : taggedBlock4 B345 tags345_6 = (-3145244938737934520841202080000) := by decide +kernel


theorem score345_5 : Erdos23Certificate89H8.block5 B345 = (-1618936530164553600000000000000) := by decide +kernel


theorem score345_6 : taggedBlock6 B345 tags345_6 = (-3507909500087128900402974720000) := by decide +kernel


theorem score345_7 : taggedBlock7 B345 tags345_6 = (0) := by decide +kernel


theorem score345_8 : fastTagged15 B345 tags345_4 + 0 = (-4993185500304532131204146188800) := by decide +kernel


theorem score345_9 : taggedBlock9 B345 tags345_6 = (0) := by decide +kernel


theorem score345_10 : fastTagged21 B345 tags345_4 + 0 = (8315462376516174344474108520960) := by decide +kernel


theorem score345_11 : taggedBlock11 B345 tags345_6 = (58331717139607133582840223744000) := by decide +kernel


theorem score345_12 : taggedBlock12 B345 tags345_6 = (-61402587234410822400000000000000) := by decide +kernel


theorem score345_13 : fastTagged29 B345 tags345_3 + 0 = (-4686845081918865771957789830400) := by decide +kernel


theorem score345_14 : fastTagged30 B345 tags345_4 + 0 = (23098099927285002601175443603200) := by decide +kernel


theorem score345_15 : fastTagged31 B345 tags345_4 + 0 = (13895009892278723114111172253440) := by decide +kernel


theorem score345_16 : taggedBlock16 B345 tags345_6 = (-5103450643116228480000000000000) := by decide +kernel


theorem score345_17 : fastTagged37 B345 tags345_3 + 0 = (-17316264282268910038750673942400) := by decide +kernel


theorem score345_18 : taggedBlock18 B345 tags345_6 = (22897528451028443520000000000000) := by decide +kernel


theorem score345_19 : fastTagged43 B345 tags345_4 + 0 = (22530775959313910586173234177280) := by decide +kernel


theorem score345_20 : taggedBlock20 B345 tags345_6 = (1285532844838925760000000000000) := by decide +kernel


theorem score345_21 : fastTagged48 B345 tags345_3 + 0 = (-4140450913501026047186413180800) := by decide +kernel


theorem score345_22 : fastTagged49 B345 tags345_2 + 0 = (-3313934171045228177928169920000) := by decide +kernel


theorem score345_23 : taggedBlock23 B345 tags345_6 = (-2259917612583079680000000000000) := by decide +kernel


theorem score345_24 : fastTagged51 B345 tags345_2 + 0 = (879742357601498819170803244800) := by decide +kernel


theorem score345_25 : Erdos23Certificate89H8.block25 B345 = (-11458764086056455168000000000000) := by decide +kernel


theorem score345_26 : taggedBlock26 B345 tags345_6 = (0) := by decide +kernel


theorem score345_27 : Erdos23Certificate89H8.compressedBlock27 B345 = (-245770393663206720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked345 : score (Erdos23Enumeration.matrix 8 0x20499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B345 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B345 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B345 x y = Erdos23Certificate89H8Core.B345 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B345 symmetric Erdos23Certificate89H8Core.tags345_2  Erdos23Certificate89H8Core.tags345_3  Erdos23Certificate89H8Core.tags345_4  Erdos23Certificate89H8Core.tags345_6
    Erdos23Certificate89H8Core.tagsOK345_2 Erdos23Certificate89H8Core.labelsOK345_2 Erdos23Certificate89H8Core.tagsOK345_3 Erdos23Certificate89H8Core.labelsOK345_3 Erdos23Certificate89H8Core.tagsOK345_4 Erdos23Certificate89H8Core.labelsOK345_4 Erdos23Certificate89H8Core.tagsOK345_6 Erdos23Certificate89H8Core.labelsOK345_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score345_0, Erdos23Certificate89H8Core.score345_1, Erdos23Certificate89H8Core.score345_2, Erdos23Certificate89H8Core.score345_3, Erdos23Certificate89H8Core.score345_4, Erdos23Certificate89H8Core.score345_5, Erdos23Certificate89H8Core.score345_6, Erdos23Certificate89H8Core.score345_7, Erdos23Certificate89H8Core.score345_8, Erdos23Certificate89H8Core.score345_9, Erdos23Certificate89H8Core.score345_10, Erdos23Certificate89H8Core.score345_11, Erdos23Certificate89H8Core.score345_12, Erdos23Certificate89H8Core.score345_13, Erdos23Certificate89H8Core.score345_14, Erdos23Certificate89H8Core.score345_15, Erdos23Certificate89H8Core.score345_16, Erdos23Certificate89H8Core.score345_17, Erdos23Certificate89H8Core.score345_18, Erdos23Certificate89H8Core.score345_19, Erdos23Certificate89H8Core.score345_20, Erdos23Certificate89H8Core.score345_21, Erdos23Certificate89H8Core.score345_22, Erdos23Certificate89H8Core.score345_23, Erdos23Certificate89H8Core.score345_24, Erdos23Certificate89H8Core.score345_25, Erdos23Certificate89H8Core.score345_26, Erdos23Certificate89H8Core.score345_27]
  decide +kernel

end Erdos23Certificate89H8
