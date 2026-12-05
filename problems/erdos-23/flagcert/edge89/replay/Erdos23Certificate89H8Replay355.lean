import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B355 : Matrix 8 := fromRows 8 #[230, 25, 25, 38, 6, 9, 1, 1]

def tags355_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK355_2 : checkFootprintTags B355 2 tags355_2 = true := by decide +kernel
theorem labelsOK355_2 : checkTagLabels models2 tags355_2 = true := by decide +kernel

def tags355_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [0, 7, 3]), (1, [0, 5, 4]), (1, [0, 6, 4]), (1, [0, 7, 4]), (3, [0, 5, 6]), (3, [0, 5, 7]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK355_3 : checkFootprintTags B355 3 tags355_3 = true := by decide +kernel
theorem labelsOK355_3 : checkTagLabels models3 tags355_3 = true := by decide +kernel

def tags355_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (13, [0, 1, 3, 7]), (13, [0, 1, 4, 5]), (13, [0, 1, 4, 6]), (13, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (11, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (13, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (11, [0, 2, 5, 6]), (11, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (1, [0, 7, 3, 4]), (13, [0, 5, 3, 6]), (13, [0, 5, 3, 7]), (3, [0, 6, 7, 3]), (3, [0, 5, 6, 4]), (3, [0, 5, 7, 4]), (3, [0, 6, 7, 4]), (11, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (1, [1, 4, 5, 6]), (1, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 5, 4, 6]), (1, [3, 5, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK355_4 : checkFootprintTags B355 4 tags355_4 = true := by decide +kernel
theorem labelsOK355_4 : checkTagLabels models4 tags355_4 = true := by decide +kernel

def tags355_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (3302, [1, 2, 0, 7, 3, 4]), (1246, [0, 3, 1, 2, 5, 6]), (1246, [0, 3, 1, 2, 5, 7]), (1118, [0, 3, 1, 2, 6, 7]), (1118, [0, 4, 1, 2, 5, 6]), (1118, [0, 4, 1, 2, 5, 7]), (1118, [0, 4, 1, 2, 6, 7]), (1099, [0, 1, 2, 5, 6, 7]), (1197, [0, 1, 3, 5, 4, 6]), (1197, [0, 1, 3, 5, 4, 7]), (1109, [0, 1, 3, 4, 6, 7]), (1118, [0, 3, 1, 5, 6, 7]), (1101, [0, 1, 4, 5, 6, 7]), (1197, [0, 2, 3, 5, 4, 6]), (1197, [0, 2, 3, 5, 4, 7]), (1109, [0, 2, 3, 4, 6, 7]), (1118, [0, 3, 2, 5, 6, 7]), (1101, [0, 2, 4, 5, 6, 7]), (77, [0, 5, 3, 6, 7, 4]), (94, [3, 4, 1, 2, 5, 6]), (94, [3, 4, 1, 2, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (3, [4, 1, 2, 5, 6, 7]), (13, [1, 3, 5, 4, 6, 7]), (13, [2, 3, 5, 4, 6, 7])]
theorem tagsOK355_6 : checkFootprintTags B355 6 tags355_6 = true := by decide +kernel
theorem labelsOK355_6 : checkTagLabels models6 tags355_6 = true := by decide +kernel


theorem score355_0 : Erdos23Certificate89H8.block0 B355 = (-21796682915108344320000000000000) := by decide +kernel


theorem score355_1 : fastTagged1 B355 tags355_4 + 0 = (0) := by decide +kernel


theorem score355_2 : Erdos23Certificate89H8.independentPairScore B355 + (tg3 B355 tags355_6 + 0) = (0) := by decide +kernel


theorem score355_3 : fastTagged4 B355 tags355_4 + 0 = (27995635404504598347075451200) := by decide +kernel


theorem score355_4 : taggedBlock4 B355 tags355_6 = (1895661872141061692094977088000) := by decide +kernel


theorem score355_5 : Erdos23Certificate89H8.block5 B355 = (-394144376097225600000000000000) := by decide +kernel


theorem score355_6 : taggedBlock6 B355 tags355_6 = (-6279163066856433600000000000000) := by decide +kernel


theorem score355_7 : taggedBlock7 B355 tags355_6 = (0) := by decide +kernel


theorem score355_8 : fastTagged15 B355 tags355_4 + 0 = (12009166303102202988529646048640) := by decide +kernel


theorem score355_9 : taggedBlock9 B355 tags355_6 = (-37058962730678380800000000000000) := by decide +kernel


theorem score355_10 : fastTagged21 B355 tags355_4 + 0 = (3616844078641914249209768540160) := by decide +kernel


theorem score355_11 : taggedBlock11 B355 tags355_6 = (-1428320914174123200000000000000) := by decide +kernel


theorem score355_12 : taggedBlock12 B355 tags355_6 = (-17205003651767500800000000000000) := by decide +kernel


theorem score355_13 : fastTagged29 B355 tags355_3 + 0 = (3331570508838031777267842460800) := by decide +kernel


theorem score355_14 : fastTagged30 B355 tags355_4 + 0 = (-3379741010889709749231838982400) := by decide +kernel


theorem score355_15 : fastTagged31 B355 tags355_4 + 0 = (28249130182937781813562637675520) := by decide +kernel


theorem score355_16 : taggedBlock16 B355 tags355_6 = (684337942057714560000000000000) := by decide +kernel


theorem score355_17 : fastTagged37 B355 tags355_3 + 0 = (6468643704194131744418970528000) := by decide +kernel


theorem score355_18 : taggedBlock18 B355 tags355_6 = (0) := by decide +kernel


theorem score355_19 : fastTagged43 B355 tags355_4 + 0 = (5542455464546812809590447205120) := by decide +kernel


theorem score355_20 : taggedBlock20 B355 tags355_6 = (42369610640752644480000000000000) := by decide +kernel


theorem score355_21 : fastTagged48 B355 tags355_3 + 0 = (-6184898007880015148899398470400) := by decide +kernel


theorem score355_22 : fastTagged49 B355 tags355_2 + 0 = (2667394200879577032931888128000) := by decide +kernel


theorem score355_23 : taggedBlock23 B355 tags355_6 = (-9549974427367207680000000000000) := by decide +kernel


theorem score355_24 : fastTagged51 B355 tags355_2 + 0 = (-2894678992133832663984483705600) := by decide +kernel


theorem score355_25 : Erdos23Certificate89H8.block25 B355 = (-1569244403760397056000000000000) := by decide +kernel


theorem score355_26 : taggedBlock26 B355 tags355_6 = (2298803785206223680000000000000) := by decide +kernel


theorem score355_27 : Erdos23Certificate89H8.compressedBlock27 B355 = (-1526020588636346880000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked355 : score (Erdos23Enumeration.matrix 8 0x20a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B355 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B355 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B355 x y = Erdos23Certificate89H8Core.B355 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B355 symmetric Erdos23Certificate89H8Core.tags355_2  Erdos23Certificate89H8Core.tags355_3  Erdos23Certificate89H8Core.tags355_4  Erdos23Certificate89H8Core.tags355_6
    Erdos23Certificate89H8Core.tagsOK355_2 Erdos23Certificate89H8Core.labelsOK355_2 Erdos23Certificate89H8Core.tagsOK355_3 Erdos23Certificate89H8Core.labelsOK355_3 Erdos23Certificate89H8Core.tagsOK355_4 Erdos23Certificate89H8Core.labelsOK355_4 Erdos23Certificate89H8Core.tagsOK355_6 Erdos23Certificate89H8Core.labelsOK355_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score355_0, Erdos23Certificate89H8Core.score355_1, Erdos23Certificate89H8Core.score355_2, Erdos23Certificate89H8Core.score355_3, Erdos23Certificate89H8Core.score355_4, Erdos23Certificate89H8Core.score355_5, Erdos23Certificate89H8Core.score355_6, Erdos23Certificate89H8Core.score355_7, Erdos23Certificate89H8Core.score355_8, Erdos23Certificate89H8Core.score355_9, Erdos23Certificate89H8Core.score355_10, Erdos23Certificate89H8Core.score355_11, Erdos23Certificate89H8Core.score355_12, Erdos23Certificate89H8Core.score355_13, Erdos23Certificate89H8Core.score355_14, Erdos23Certificate89H8Core.score355_15, Erdos23Certificate89H8Core.score355_16, Erdos23Certificate89H8Core.score355_17, Erdos23Certificate89H8Core.score355_18, Erdos23Certificate89H8Core.score355_19, Erdos23Certificate89H8Core.score355_20, Erdos23Certificate89H8Core.score355_21, Erdos23Certificate89H8Core.score355_22, Erdos23Certificate89H8Core.score355_23, Erdos23Certificate89H8Core.score355_24, Erdos23Certificate89H8Core.score355_25, Erdos23Certificate89H8Core.score355_26, Erdos23Certificate89H8Core.score355_27]
  decide +kernel

end Erdos23Certificate89H8
