import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B98 : Matrix 8 := fromRows 8 #[6, 73, 209, 162, 36, 24, 6, 12]

def tags98_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (1, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK98_2 : checkFootprintTags B98 2 tags98_2 = true := by decide +kernel
theorem labelsOK98_2 : checkTagLabels models2 tags98_2 = true := by decide +kernel

def tags98_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [3, 7, 0]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (1, [2, 7, 1]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (3, [7, 2, 3]), (3, [4, 2, 5]), (3, [2, 4, 6]), (3, [2, 4, 7]), (1, [2, 6, 5]), (1, [2, 7, 5]), (3, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 7, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (1, [3, 7, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK98_3 : checkFootprintTags B98 3 tags98_3 = true := by decide +kernel
theorem labelsOK98_3 : checkTagLabels models3 tags98_3 = true := by decide +kernel

def tags98_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (13, [0, 2, 7, 1]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (3, [1, 0, 6, 5]), (1, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (13, [2, 7, 3, 0]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (3, [2, 0, 7, 5]), (11, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (1, [3, 7, 0, 4]), (1, [3, 5, 0, 6]), (3, [3, 5, 7, 0]), (1, [3, 7, 0, 6]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (13, [3, 7, 2, 1]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (3, [2, 4, 7, 1]), (3, [6, 1, 2, 5]), (1, [2, 7, 1, 5]), (13, [2, 6, 1, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (3, [3, 1, 7, 4]), (13, [1, 3, 5, 6]), (11, [3, 1, 5, 7]), (13, [1, 3, 7, 6]), (12, [1, 4, 5, 6]), (1, [4, 5, 1, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (13, [2, 7, 3, 4]), (12, [2, 3, 5, 6]), (13, [3, 7, 2, 5]), (13, [2, 7, 3, 6]), (13, [2, 4, 5, 6]), (13, [2, 4, 5, 7]), (11, [2, 4, 6, 7]), (3, [2, 6, 7, 5]), (3, [5, 3, 4, 6]), (13, [3, 5, 4, 7]), (1, [3, 7, 4, 6]), (3, [3, 5, 7, 6]), (1, [4, 5, 6, 7])]
theorem tagsOK98_4 : checkFootprintTags B98 4 tags98_4 = true := by decide +kernel
theorem labelsOK98_4 : checkTagLabels models4 tags98_4 = true := by decide +kernel

def tags98_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (1260, [2, 1, 3, 7, 0, 4]), (3298, [1, 2, 3, 5, 0, 6]), (1260, [3, 0, 2, 7, 1, 5]), (3308, [1, 2, 7, 3, 0, 6]), (3298, [2, 1, 4, 5, 0, 6]), (1187, [2, 0, 4, 5, 1, 7]), (1118, [2, 1, 0, 6, 4, 7]), (94, [2, 1, 0, 6, 7, 5]), (1110, [1, 5, 3, 4, 0, 6]), (1187, [3, 1, 5, 4, 0, 7]), (77, [1, 3, 7, 0, 6, 4]), (1109, [1, 3, 5, 7, 0, 6]), (76, [1, 4, 5, 0, 6, 7]), (1110, [2, 5, 4, 3, 0, 6]), (1260, [2, 3, 5, 4, 7, 0]), (1101, [2, 7, 3, 0, 4, 6]), (1110, [2, 3, 7, 5, 0, 6]), (1101, [2, 4, 5, 0, 6, 7]), (13, [3, 5, 4, 7, 0, 6]), (3440, [1, 2, 5, 4, 3, 6]), (1260, [3, 2, 4, 5, 7, 1]), (1260, [2, 1, 3, 7, 6, 4]), (1260, [3, 2, 6, 1, 7, 5]), (1187, [2, 4, 6, 1, 5, 7]), (1187, [3, 1, 5, 4, 6, 7]), (1260, [2, 3, 5, 4, 7, 6])]
theorem tagsOK98_6 : checkFootprintTags B98 6 tags98_6 = true := by decide +kernel
theorem labelsOK98_6 : checkTagLabels models6 tags98_6 = true := by decide +kernel


theorem score98_0 : Erdos23Certificate89H8.block0 B98 = (-21796682915108344320000000000000) := by decide +kernel


theorem score98_1 : fastTagged1 B98 tags98_4 + 0 = (2953140483384298925956243716480) := by decide +kernel


theorem score98_2 : Erdos23Certificate89H8.independentPairScore B98 + (tg3 B98 tags98_6 + 0) = (0) := by decide +kernel


theorem score98_3 : fastTagged4 B98 tags98_4 + 0 = (367772795126461426329914932800) := by decide +kernel


theorem score98_4 : taggedBlock4 B98 tags98_6 = (0) := by decide +kernel


theorem score98_5 : Erdos23Certificate89H8.block5 B98 = (-223456089322730880000000000000) := by decide +kernel


theorem score98_6 : taggedBlock6 B98 tags98_6 = (18529261254928116000000000000000) := by decide +kernel


theorem score98_7 : taggedBlock7 B98 tags98_6 = (-7694598953285339166841049280000) := by decide +kernel


theorem score98_8 : fastTagged15 B98 tags98_4 + 0 = (-3758908925544942494172936211200) := by decide +kernel


theorem score98_9 : taggedBlock9 B98 tags98_6 = (37312016333276916000000000000000) := by decide +kernel


theorem score98_10 : fastTagged21 B98 tags98_4 + 0 = (2781088668041727799548780261120) := by decide +kernel


theorem score98_11 : taggedBlock11 B98 tags98_6 = (-5919600827531960384545300032000) := by decide +kernel


theorem score98_12 : taggedBlock12 B98 tags98_6 = (0) := by decide +kernel


theorem score98_13 : memoGram29 B98 tags98_3 + 0 = (-9515632172177185041738177504000) := by decide +kernel


theorem score98_14 : fusedGram30 B98 tags98_4 + 0 = (1657749792535150084335793831680) := by decide +kernel


theorem score98_15 : fastTagged31 B98 tags98_4 + 0 = (-4209757880866672284328538088960) := by decide +kernel


theorem score98_16 : taggedBlock16 B98 tags98_6 = (-4771465447106413440000000000000) := by decide +kernel


theorem score98_17 : memoGram37 B98 tags98_3 + 0 = (2194851080583695664503160480000) := by decide +kernel


theorem score98_18 : taggedBlock18 B98 tags98_6 = (8920634740023283200000000000000) := by decide +kernel


theorem score98_19 : fastTagged43 B98 tags98_4 + 0 = (-1284137262179627932636159057920) := by decide +kernel


theorem score98_20 : taggedBlock20 B98 tags98_6 = (-6144338103059661120000000000000) := by decide +kernel


theorem score98_21 : memoGram48 B98 tags98_3 + 0 = (2219553697037866359393304435200) := by decide +kernel


theorem score98_22 : quadFast49 B98 tags98_2 + 0 = (-2268166408921081338407160192000) := by decide +kernel


theorem score98_23 : taggedBlock23 B98 tags98_6 = (-1476236504993785920000000000000) := by decide +kernel


theorem score98_24 : memoGram51 B98 tags98_2 + 0 = (-1305907389330713018997662592000) := by decide +kernel


theorem score98_25 : Erdos23Certificate89H8.block25 B98 = (178334433320972544000000000000) := by decide +kernel


theorem score98_26 : taggedBlock26 B98 tags98_6 = (0) := by decide +kernel


theorem score98_27 : Erdos23Certificate89H8.compressedBlock27 B98 = (-6850344692252033280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked98 : score (Erdos23Enumeration.matrix 8 0x1836113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B98 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B98 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B98 x y = Erdos23Certificate89H8Core.B98 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B98 symmetric Erdos23Certificate89H8Core.tags98_2  Erdos23Certificate89H8Core.tags98_3  Erdos23Certificate89H8Core.tags98_4  Erdos23Certificate89H8Core.tags98_6
    Erdos23Certificate89H8Core.tagsOK98_2 Erdos23Certificate89H8Core.labelsOK98_2 Erdos23Certificate89H8Core.tagsOK98_3 Erdos23Certificate89H8Core.labelsOK98_3 Erdos23Certificate89H8Core.tagsOK98_4 Erdos23Certificate89H8Core.labelsOK98_4 Erdos23Certificate89H8Core.tagsOK98_6 Erdos23Certificate89H8Core.labelsOK98_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score98_0, Erdos23Certificate89H8Core.score98_1, Erdos23Certificate89H8Core.score98_2, Erdos23Certificate89H8Core.score98_3, Erdos23Certificate89H8Core.score98_4, Erdos23Certificate89H8Core.score98_5, Erdos23Certificate89H8Core.score98_6, Erdos23Certificate89H8Core.score98_7, Erdos23Certificate89H8Core.score98_8, Erdos23Certificate89H8Core.score98_9, Erdos23Certificate89H8Core.score98_10, Erdos23Certificate89H8Core.score98_11, Erdos23Certificate89H8Core.score98_12, Erdos23Certificate89H8Core.score98_13, Erdos23Certificate89H8Core.score98_14, Erdos23Certificate89H8Core.score98_15, Erdos23Certificate89H8Core.score98_16, Erdos23Certificate89H8Core.score98_17, Erdos23Certificate89H8Core.score98_18, Erdos23Certificate89H8Core.score98_19, Erdos23Certificate89H8Core.score98_20, Erdos23Certificate89H8Core.score98_21, Erdos23Certificate89H8Core.score98_22, Erdos23Certificate89H8Core.score98_23, Erdos23Certificate89H8Core.score98_24, Erdos23Certificate89H8Core.score98_25, Erdos23Certificate89H8Core.score98_26, Erdos23Certificate89H8Core.score98_27]
  decide +kernel

end Erdos23Certificate89H8
