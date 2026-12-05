import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B367 : Matrix 8 := fromRows 8 #[230, 25, 25, 38, 70, 9, 17, 1]

def tags367_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK367_2 : checkFootprintTags B367 2 tags367_2 = true := by decide +kernel
theorem labelsOK367_2 : checkTagLabels models2 tags367_2 = true := by decide +kernel

def tags367_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [0, 7, 3]), (1, [0, 5, 4]), (3, [6, 0, 4]), (1, [0, 7, 4]), (3, [0, 5, 6]), (3, [0, 5, 7]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (0, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK367_3 : checkFootprintTags B367 3 tags367_3 = true := by decide +kernel
theorem labelsOK367_3 : checkTagLabels models3 tags367_3 = true := by decide +kernel

def tags367_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (13, [0, 1, 3, 7]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (13, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (11, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (13, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (13, [0, 2, 4, 7]), (11, [0, 2, 5, 6]), (11, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (1, [0, 7, 3, 4]), (13, [0, 5, 3, 6]), (13, [0, 5, 3, 7]), (3, [0, 6, 7, 3]), (13, [0, 6, 4, 5]), (3, [0, 5, 7, 4]), (13, [0, 6, 4, 7]), (11, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (3, [4, 1, 6, 5]), (1, [1, 4, 5, 7]), (3, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (3, [4, 2, 6, 5]), (1, [2, 4, 5, 7]), (3, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (12, [3, 4, 6, 5]), (1, [3, 5, 4, 7]), (1, [4, 6, 3, 7]), (1, [3, 5, 6, 7]), (1, [4, 6, 5, 7])]
theorem tagsOK367_4 : checkFootprintTags B367 4 tags367_4 = true := by decide +kernel
theorem labelsOK367_4 : checkTagLabels models4 tags367_4 = true := by decide +kernel

def tags367_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (3302, [1, 2, 0, 7, 3, 4]), (1246, [0, 3, 1, 2, 5, 6]), (1246, [0, 3, 1, 2, 5, 7]), (1118, [0, 3, 1, 2, 6, 7]), (1246, [0, 4, 1, 2, 6, 5]), (1118, [0, 4, 1, 2, 5, 7]), (1246, [0, 4, 1, 2, 6, 7]), (1099, [0, 1, 2, 5, 6, 7]), (3448, [0, 3, 4, 1, 6, 5]), (1197, [0, 1, 3, 5, 4, 7]), (1197, [0, 1, 4, 6, 3, 7]), (1118, [0, 3, 1, 5, 6, 7]), (1118, [0, 4, 1, 6, 5, 7]), (3448, [0, 3, 4, 2, 6, 5]), (1197, [0, 2, 3, 5, 4, 7]), (1197, [0, 2, 4, 6, 3, 7]), (1118, [0, 3, 2, 5, 6, 7]), (1118, [0, 4, 2, 6, 5, 7]), (1187, [0, 5, 6, 4, 3, 7]), (1182, [3, 4, 1, 2, 6, 5]), (94, [3, 4, 1, 2, 5, 7]), (94, [4, 3, 1, 2, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (11, [4, 1, 2, 6, 5, 7]), (86, [3, 4, 1, 6, 5, 7]), (86, [3, 4, 2, 6, 5, 7])]
theorem tagsOK367_6 : checkFootprintTags B367 6 tags367_6 = true := by decide +kernel
theorem labelsOK367_6 : checkTagLabels models6 tags367_6 = true := by decide +kernel


theorem score367_0 : Erdos23Certificate89H8.block0 B367 = (-34668739754739256320000000000000) := by decide +kernel


theorem score367_1 : fastTagged1 B367 tags367_4 + 0 = (-2176231976859910861310234618880) := by decide +kernel


theorem score367_2 : Erdos23Certificate89H8.independentPairScore B367 + (tg3 B367 tags367_6 + 0) = (0) := by decide +kernel


theorem score367_3 : fastTagged4 B367 tags367_4 + 0 = (161363972514434717389430449920) := by decide +kernel


theorem score367_4 : taggedBlock4 B367 tags367_6 = (795926549679961457076536448000) := by decide +kernel


theorem score367_5 : Erdos23Certificate89H8.block5 B367 = (1094212875533057280000000000000) := by decide +kernel


theorem score367_6 : taggedBlock6 B367 tags367_6 = (-17695810961174554057662253056000) := by decide +kernel


theorem score367_7 : taggedBlock7 B367 tags367_6 = (0) := by decide +kernel


theorem score367_8 : fastTagged15 B367 tags367_4 + 0 = (4486843288413308857284959385600) := by decide +kernel


theorem score367_9 : taggedBlock9 B367 tags367_6 = (-15135789699339281280000000000000) := by decide +kernel


theorem score367_10 : fastTagged21 B367 tags367_4 + 0 = (-4753254679889092981974155681280) := by decide +kernel


theorem score367_11 : taggedBlock11 B367 tags367_6 = (1207613759318588160000000000000) := by decide +kernel


theorem score367_12 : taggedBlock12 B367 tags367_6 = (-5832280236265781760000000000000) := by decide +kernel


theorem score367_13 : fastTagged29 B367 tags367_3 + 0 = (6853031500671387700752912998400) := by decide +kernel


theorem score367_14 : fastTagged30 B367 tags367_4 + 0 = (5342838470534036132553093949440) := by decide +kernel


theorem score367_15 : fastTagged31 B367 tags367_4 + 0 = (13867157882937969995733421328640) := by decide +kernel


theorem score367_16 : taggedBlock16 B367 tags367_6 = (-194812387828248960000000000000) := by decide +kernel


theorem score367_17 : fastTagged37 B367 tags367_3 + 0 = (10129938355423219948297061702400) := by decide +kernel


theorem score367_18 : taggedBlock18 B367 tags367_6 = (-872458973389301760000000000000) := by decide +kernel


theorem score367_19 : fastTagged43 B367 tags367_4 + 0 = (10073716198464755949063213588480) := by decide +kernel


theorem score367_20 : taggedBlock20 B367 tags367_6 = (26971625419741537920000000000000) := by decide +kernel


theorem score367_21 : fastTagged48 B367 tags367_3 + 0 = (-6740233447214082719041293724800) := by decide +kernel


theorem score367_22 : fastTagged49 B367 tags367_2 + 0 = (-21476717613044952698851488000) := by decide +kernel


theorem score367_23 : taggedBlock23 B367 tags367_6 = (16767130674003494400000000000000) := by decide +kernel


theorem score367_24 : fastTagged51 B367 tags367_2 + 0 = (-875567948984878821236300736000) := by decide +kernel


theorem score367_25 : Erdos23Certificate89H8.block25 B367 = (-8759373048453734784000000000000) := by decide +kernel


theorem score367_26 : taggedBlock26 B367 tags367_6 = (1700484991796384640000000000000) := by decide +kernel


theorem score367_27 : Erdos23Certificate89H8.compressedBlock27 B367 = (-1834047989236330560000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked367 : score (Erdos23Enumeration.matrix 8 0x28a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B367 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B367 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B367 x y = Erdos23Certificate89H8Core.B367 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B367 symmetric Erdos23Certificate89H8Core.tags367_2  Erdos23Certificate89H8Core.tags367_3  Erdos23Certificate89H8Core.tags367_4  Erdos23Certificate89H8Core.tags367_6
    Erdos23Certificate89H8Core.tagsOK367_2 Erdos23Certificate89H8Core.labelsOK367_2 Erdos23Certificate89H8Core.tagsOK367_3 Erdos23Certificate89H8Core.labelsOK367_3 Erdos23Certificate89H8Core.tagsOK367_4 Erdos23Certificate89H8Core.labelsOK367_4 Erdos23Certificate89H8Core.tagsOK367_6 Erdos23Certificate89H8Core.labelsOK367_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score367_0, Erdos23Certificate89H8Core.score367_1, Erdos23Certificate89H8Core.score367_2, Erdos23Certificate89H8Core.score367_3, Erdos23Certificate89H8Core.score367_4, Erdos23Certificate89H8Core.score367_5, Erdos23Certificate89H8Core.score367_6, Erdos23Certificate89H8Core.score367_7, Erdos23Certificate89H8Core.score367_8, Erdos23Certificate89H8Core.score367_9, Erdos23Certificate89H8Core.score367_10, Erdos23Certificate89H8Core.score367_11, Erdos23Certificate89H8Core.score367_12, Erdos23Certificate89H8Core.score367_13, Erdos23Certificate89H8Core.score367_14, Erdos23Certificate89H8Core.score367_15, Erdos23Certificate89H8Core.score367_16, Erdos23Certificate89H8Core.score367_17, Erdos23Certificate89H8Core.score367_18, Erdos23Certificate89H8Core.score367_19, Erdos23Certificate89H8Core.score367_20, Erdos23Certificate89H8Core.score367_21, Erdos23Certificate89H8Core.score367_22, Erdos23Certificate89H8Core.score367_23, Erdos23Certificate89H8Core.score367_24, Erdos23Certificate89H8Core.score367_25, Erdos23Certificate89H8Core.score367_26, Erdos23Certificate89H8Core.score367_27]
  decide +kernel

end Erdos23Certificate89H8
