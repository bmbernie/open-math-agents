import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B25 : Matrix 8 := fromRows 8 #[18, 33, 72, 132, 1, 2, 4, 8]

def tags25_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK25_2 : checkFootprintTags B25 2 tags25_2 = true := by decide +kernel
theorem labelsOK25_2 : checkTagLabels models2 tags25_2 = true := by decide +kernel

def tags25_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (1, [2, 6, 0]), (0, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [3, 7, 0]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (1, [3, 7, 1]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (0, [2, 4, 5]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK25_3 : checkFootprintTags B25 3 tags25_3 = true := by decide +kernel
theorem labelsOK25_3 : checkTagLabels models3 tags25_3 = true := by decide +kernel

def tags25_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [1, 0, 5, 2]), (12, [0, 2, 6, 1]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [1, 0, 5, 3]), (1, [0, 1, 3, 6]), (12, [0, 3, 7, 1]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (1, [2, 3, 0, 5]), (3, [2, 3, 6, 0]), (3, [3, 2, 7, 0]), (1, [0, 4, 2, 5]), (12, [0, 2, 6, 4]), (1, [0, 4, 2, 7]), (1, [2, 6, 0, 5]), (0, [0, 2, 5, 7]), (1, [2, 6, 0, 7]), (1, [0, 4, 3, 5]), (1, [0, 4, 3, 6]), (12, [0, 3, 7, 4]), (0, [0, 3, 5, 6]), (1, [3, 7, 0, 5]), (1, [3, 7, 0, 6]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (12, [1, 2, 3, 5]), (3, [2, 3, 6, 1]), (3, [3, 2, 7, 1]), (1, [1, 5, 2, 4]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (1, [2, 6, 1, 7]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (1, [3, 7, 1, 4]), (1, [1, 5, 3, 6]), (12, [1, 3, 7, 5]), (1, [3, 7, 1, 6]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (3, [2, 3, 6, 4]), (3, [3, 2, 7, 4]), (3, [2, 3, 6, 5]), (3, [3, 2, 7, 5]), (13, [2, 3, 7, 6]), (1, [2, 6, 4, 5]), (0, [2, 4, 5, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (1, [3, 7, 4, 5]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK25_4 : checkFootprintTags B25 4 tags25_4 = true := by decide +kernel
theorem labelsOK25_4 : checkTagLabels models4 tags25_4 = true := by decide +kernel

def tags25_6 : List (RootTag 8) := [(1185, [0, 1, 2, 3, 5, 4]), (1108, [0, 2, 3, 6, 1, 4]), (1108, [0, 3, 2, 7, 1, 4]), (1108, [1, 2, 3, 6, 0, 5]), (1108, [1, 3, 2, 7, 0, 5]), (1185, [2, 3, 0, 1, 7, 6]), (1185, [0, 1, 2, 6, 5, 4]), (13, [0, 1, 5, 4, 2, 7]), (76, [0, 2, 6, 1, 4, 7]), (76, [1, 2, 6, 0, 5, 7]), (13, [0, 1, 5, 4, 3, 6]), (1185, [0, 1, 3, 7, 5, 4]), (76, [0, 3, 7, 1, 4, 6]), (76, [1, 3, 7, 0, 5, 6]), (13, [0, 1, 5, 4, 6, 7]), (76, [2, 0, 4, 3, 6, 5]), (76, [3, 0, 4, 2, 7, 5]), (1185, [2, 3, 0, 4, 7, 6]), (13, [2, 3, 7, 6, 0, 5]), (12, [0, 2, 6, 4, 5, 7]), (12, [0, 3, 7, 4, 5, 6]), (76, [2, 1, 5, 3, 6, 4]), (76, [3, 1, 5, 2, 7, 4]), (13, [2, 3, 7, 6, 1, 4]), (1185, [2, 3, 1, 5, 7, 6]), (12, [1, 2, 6, 5, 4, 7]), (12, [1, 3, 7, 5, 4, 6]), (13, [2, 3, 7, 6, 4, 5])]
theorem tagsOK25_6 : checkFootprintTags B25 6 tags25_6 = true := by decide +kernel
theorem labelsOK25_6 : checkTagLabels models6 tags25_6 = true := by decide +kernel


theorem score25_0 : Erdos23Certificate89H8.block0 B25 = (29691544443415303680000000000000) := by decide +kernel


theorem score25_1 : fastTagged1 B25 tags25_4 + 0 = (-4660428668099700829818849154560) := by decide +kernel


theorem score25_2 : Erdos23Certificate89H8.independentPairScore B25 + (tg3 B25 tags25_6 + 0) = (0) := by decide +kernel


theorem score25_3 : fastTagged4 B25 tags25_4 + 0 = (-3239620743613032877750396631040) := by decide +kernel


theorem score25_4 : taggedBlock4 B25 tags25_6 = (0) := by decide +kernel


theorem score25_5 : Erdos23Certificate89H8.block5 B25 = (0) := by decide +kernel


theorem score25_6 : taggedBlock6 B25 tags25_6 = (-54470121496396496457562017792000) := by decide +kernel


theorem score25_7 : taggedBlock7 B25 tags25_6 = (0) := by decide +kernel


theorem score25_8 : fastTagged15 B25 tags25_4 + 0 = (0) := by decide +kernel


theorem score25_9 : taggedBlock9 B25 tags25_6 = (21610851032051930880000000000000) := by decide +kernel


theorem score25_10 : fastTagged21 B25 tags25_4 + 0 = (11947514566601192380699574476800) := by decide +kernel


theorem score25_11 : taggedBlock11 B25 tags25_6 = (11359461729006938773560305664000) := by decide +kernel


theorem score25_12 : taggedBlock12 B25 tags25_6 = (0) := by decide +kernel


theorem score25_13 : fastTagged29 B25 tags25_3 + 0 = (681360696861380539906910515200) := by decide +kernel


theorem score25_14 : fastTagged30 B25 tags25_4 + 0 = (14510150208965945018893869457920) := by decide +kernel


theorem score25_15 : fastTagged31 B25 tags25_4 + 0 = (0) := by decide +kernel


theorem score25_16 : taggedBlock16 B25 tags25_6 = (-19640866902733670491628881920000) := by decide +kernel


theorem score25_17 : fastTagged37 B25 tags25_3 + 0 = (761706173495558960797139827200) := by decide +kernel


theorem score25_18 : taggedBlock18 B25 tags25_6 = (0) := by decide +kernel


theorem score25_19 : fastTagged43 B25 tags25_4 + 0 = (15249428139794401370517709363200) := by decide +kernel


theorem score25_20 : taggedBlock20 B25 tags25_6 = (0) := by decide +kernel


theorem score25_21 : fastTagged48 B25 tags25_3 + 0 = (-5016080860045783717674159628800) := by decide +kernel


theorem score25_22 : fastTagged49 B25 tags25_2 + 0 = (-296321355797858182086704640000) := by decide +kernel


theorem score25_23 : taggedBlock23 B25 tags25_6 = (0) := by decide +kernel


theorem score25_24 : fastTagged51 B25 tags25_2 + 0 = (-982749898155699878352257894400) := by decide +kernel


theorem score25_25 : Erdos23Certificate89H8.block25 B25 = (-21403074630145646592000000000000) := by decide +kernel


theorem score25_26 : taggedBlock26 B25 tags25_6 = (0) := by decide +kernel


theorem score25_27 : Erdos23Certificate89H8.compressedBlock27 B25 = (3780303374695921920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked25 : score (Erdos23Enumeration.matrix 8 0x1020861) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B25 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B25 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B25 x y = Erdos23Certificate89H8Core.B25 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B25 symmetric Erdos23Certificate89H8Core.tags25_2  Erdos23Certificate89H8Core.tags25_3  Erdos23Certificate89H8Core.tags25_4  Erdos23Certificate89H8Core.tags25_6
    Erdos23Certificate89H8Core.tagsOK25_2 Erdos23Certificate89H8Core.labelsOK25_2 Erdos23Certificate89H8Core.tagsOK25_3 Erdos23Certificate89H8Core.labelsOK25_3 Erdos23Certificate89H8Core.tagsOK25_4 Erdos23Certificate89H8Core.labelsOK25_4 Erdos23Certificate89H8Core.tagsOK25_6 Erdos23Certificate89H8Core.labelsOK25_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score25_0, Erdos23Certificate89H8Core.score25_1, Erdos23Certificate89H8Core.score25_2, Erdos23Certificate89H8Core.score25_3, Erdos23Certificate89H8Core.score25_4, Erdos23Certificate89H8Core.score25_5, Erdos23Certificate89H8Core.score25_6, Erdos23Certificate89H8Core.score25_7, Erdos23Certificate89H8Core.score25_8, Erdos23Certificate89H8Core.score25_9, Erdos23Certificate89H8Core.score25_10, Erdos23Certificate89H8Core.score25_11, Erdos23Certificate89H8Core.score25_12, Erdos23Certificate89H8Core.score25_13, Erdos23Certificate89H8Core.score25_14, Erdos23Certificate89H8Core.score25_15, Erdos23Certificate89H8Core.score25_16, Erdos23Certificate89H8Core.score25_17, Erdos23Certificate89H8Core.score25_18, Erdos23Certificate89H8Core.score25_19, Erdos23Certificate89H8Core.score25_20, Erdos23Certificate89H8Core.score25_21, Erdos23Certificate89H8Core.score25_22, Erdos23Certificate89H8Core.score25_23, Erdos23Certificate89H8Core.score25_24, Erdos23Certificate89H8Core.score25_25, Erdos23Certificate89H8Core.score25_26, Erdos23Certificate89H8Core.score25_27]
  decide +kernel

end Erdos23Certificate89H8
