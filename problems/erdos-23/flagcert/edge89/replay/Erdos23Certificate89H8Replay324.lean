import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B324 : Matrix 8 := fromRows 8 #[6, 57, 25, 6, 6, 66, 160, 64]

def tags324_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK324_2 : checkFootprintTags B324 2 tags324_2 = true := by decide +kernel
theorem labelsOK324_2 : checkTagLabels models2 tags324_2 = true := by decide +kernel

def tags324_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [5, 6, 0]), (0, [0, 5, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (3, [5, 1, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (1, [6, 7, 3]), (1, [5, 6, 4]), (0, [4, 5, 7]), (1, [6, 7, 4]), (3, [6, 5, 7])]
theorem tagsOK324_3 : checkFootprintTags B324 3 tags324_3 = true := by decide +kernel
theorem labelsOK324_3 : checkTagLabels models3 tags324_3 = true := by decide +kernel

def tags324_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (13, [1, 5, 6, 0]), (3, [1, 0, 5, 7]), (12, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (12, [0, 5, 6, 2]), (1, [0, 2, 5, 7]), (12, [0, 6, 7, 2]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [5, 6, 0, 3]), (0, [0, 3, 5, 7]), (1, [6, 7, 0, 3]), (1, [5, 6, 0, 4]), (0, [0, 4, 5, 7]), (1, [6, 7, 0, 4]), (3, [6, 5, 7, 0]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (13, [1, 4, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 6, 2]), (1, [1, 5, 2, 7]), (1, [6, 7, 1, 2]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (13, [1, 5, 6, 3]), (3, [1, 3, 5, 7]), (12, [1, 6, 7, 3]), (13, [1, 5, 6, 4]), (3, [1, 4, 5, 7]), (12, [1, 6, 7, 4]), (13, [5, 6, 7, 1]), (3, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (12, [2, 5, 6, 3]), (1, [2, 3, 5, 7]), (12, [2, 6, 7, 3]), (12, [2, 5, 6, 4]), (1, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (3, [6, 5, 7, 2]), (1, [5, 6, 3, 4]), (0, [3, 4, 5, 7]), (1, [6, 7, 3, 4]), (3, [6, 5, 7, 3]), (3, [6, 5, 7, 4])]
theorem tagsOK324_4 : checkFootprintTags B324 4 tags324_4 = true := by decide +kernel
theorem labelsOK324_4 : checkTagLabels models4 tags324_4 = true := by decide +kernel

def tags324_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (3298, [1, 2, 5, 6, 0, 3]), (94, [1, 2, 0, 3, 5, 7]), (3296, [0, 3, 6, 7, 1, 2]), (3298, [1, 2, 5, 6, 0, 4]), (94, [1, 2, 0, 4, 5, 7]), (3296, [0, 4, 6, 7, 1, 2]), (1196, [0, 6, 5, 1, 7, 2]), (1101, [1, 5, 6, 0, 3, 4]), (75, [1, 0, 3, 4, 5, 7]), (1100, [1, 6, 7, 0, 3, 4]), (1110, [1, 6, 5, 7, 0, 3]), (1110, [1, 6, 5, 7, 0, 4]), (1100, [2, 5, 6, 0, 3, 4]), (11, [2, 0, 3, 4, 5, 7]), (1100, [2, 6, 7, 0, 3, 4]), (1108, [2, 6, 5, 7, 0, 3]), (1108, [2, 6, 5, 7, 0, 4]), (3, [6, 5, 7, 0, 3, 4]), (3298, [1, 2, 5, 6, 3, 4]), (94, [1, 2, 3, 4, 5, 7]), (3296, [1, 2, 6, 7, 3, 4]), (1196, [3, 6, 5, 1, 7, 2]), (1196, [4, 6, 5, 1, 7, 2]), (1110, [1, 6, 5, 7, 3, 4]), (1108, [2, 6, 5, 7, 3, 4])]
theorem tagsOK324_6 : checkFootprintTags B324 6 tags324_6 = true := by decide +kernel
theorem labelsOK324_6 : checkTagLabels models6 tags324_6 = true := by decide +kernel


theorem score324_0 : Erdos23Certificate89H8.block0 B324 = (-8924626075477432320000000000000) := by decide +kernel


theorem score324_1 : fastTagged1 B324 tags324_4 + 0 = (14633432301876764270882875937280) := by decide +kernel


theorem score324_2 : Erdos23Certificate89H8.independentPairScore B324 + (tg3 B324 tags324_6 + 0) = (0) := by decide +kernel


theorem score324_3 : fastTagged4 B324 tags324_4 + 0 = (1119176266530988499201062168320) := by decide +kernel


theorem score324_4 : taggedBlock4 B324 tags324_6 = (3377995955789041763762626656000) := by decide +kernel


theorem score324_5 : Erdos23Certificate89H8.block5 B324 = (1229135666179196160000000000000) := by decide +kernel


theorem score324_6 : taggedBlock6 B324 tags324_6 = (22733811373778688479168248992000) := by decide +kernel


theorem score324_7 : taggedBlock7 B324 tags324_6 = (0) := by decide +kernel


theorem score324_8 : fastTagged15 B324 tags324_4 + 0 = (-2043354154893852005450630985600) := by decide +kernel


theorem score324_9 : taggedBlock9 B324 tags324_6 = (0) := by decide +kernel


theorem score324_10 : fastTagged21 B324 tags324_4 + 0 = (9894682986868550135719967546880) := by decide +kernel


theorem score324_11 : taggedBlock11 B324 tags324_6 = (-62372902874624069640928424640000) := by decide +kernel


theorem score324_12 : taggedBlock12 B324 tags324_6 = (773354306510236116345024576000) := by decide +kernel


theorem score324_13 : fastTagged29 B324 tags324_3 + 0 = (-436148502065876583139244457600) := by decide +kernel


theorem score324_14 : fastTagged30 B324 tags324_4 + 0 = (-2976328353399686219702577680640) := by decide +kernel


theorem score324_15 : fastTagged31 B324 tags324_4 + 0 = (-13502870794687141837238129118720) := by decide +kernel


theorem score324_16 : taggedBlock16 B324 tags324_6 = (13201504128037580193670708800000) := by decide +kernel


theorem score324_17 : fastTagged37 B324 tags324_3 + 0 = (8282393093693628486986263747200) := by decide +kernel


theorem score324_18 : taggedBlock18 B324 tags324_6 = (22581222453300828240000000000000) := by decide +kernel


theorem score324_19 : fastTagged43 B324 tags324_4 + 0 = (239808185159165966242060761600) := by decide +kernel


theorem score324_20 : taggedBlock20 B324 tags324_6 = (-17479143831746963520000000000000) := by decide +kernel


theorem score324_21 : fastTagged48 B324 tags324_3 + 0 = (8468128386261751615957553558400) := by decide +kernel


theorem score324_22 : fastTagged49 B324 tags324_2 + 0 = (78443828729279021744632512000) := by decide +kernel


theorem score324_23 : taggedBlock23 B324 tags324_6 = (0) := by decide +kernel


theorem score324_24 : fastTagged51 B324 tags324_2 + 0 = (-1318488349108752460997194636800) := by decide +kernel


theorem score324_25 : Erdos23Certificate89H8.block25 B324 = (-2893178200049609472000000000000) := by decide +kernel


theorem score324_26 : taggedBlock26 B324 tags324_6 = (0) := by decide +kernel


theorem score324_27 : Erdos23Certificate89H8.compressedBlock27 B324 = (261696604740056640000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked324 : score (Erdos23Enumeration.matrix 8 0x81009b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B324 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B324 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B324 x y = Erdos23Certificate89H8Core.B324 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B324 symmetric Erdos23Certificate89H8Core.tags324_2  Erdos23Certificate89H8Core.tags324_3  Erdos23Certificate89H8Core.tags324_4  Erdos23Certificate89H8Core.tags324_6
    Erdos23Certificate89H8Core.tagsOK324_2 Erdos23Certificate89H8Core.labelsOK324_2 Erdos23Certificate89H8Core.tagsOK324_3 Erdos23Certificate89H8Core.labelsOK324_3 Erdos23Certificate89H8Core.tagsOK324_4 Erdos23Certificate89H8Core.labelsOK324_4 Erdos23Certificate89H8Core.tagsOK324_6 Erdos23Certificate89H8Core.labelsOK324_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score324_0, Erdos23Certificate89H8Core.score324_1, Erdos23Certificate89H8Core.score324_2, Erdos23Certificate89H8Core.score324_3, Erdos23Certificate89H8Core.score324_4, Erdos23Certificate89H8Core.score324_5, Erdos23Certificate89H8Core.score324_6, Erdos23Certificate89H8Core.score324_7, Erdos23Certificate89H8Core.score324_8, Erdos23Certificate89H8Core.score324_9, Erdos23Certificate89H8Core.score324_10, Erdos23Certificate89H8Core.score324_11, Erdos23Certificate89H8Core.score324_12, Erdos23Certificate89H8Core.score324_13, Erdos23Certificate89H8Core.score324_14, Erdos23Certificate89H8Core.score324_15, Erdos23Certificate89H8Core.score324_16, Erdos23Certificate89H8Core.score324_17, Erdos23Certificate89H8Core.score324_18, Erdos23Certificate89H8Core.score324_19, Erdos23Certificate89H8Core.score324_20, Erdos23Certificate89H8Core.score324_21, Erdos23Certificate89H8Core.score324_22, Erdos23Certificate89H8Core.score324_23, Erdos23Certificate89H8Core.score324_24, Erdos23Certificate89H8Core.score324_25, Erdos23Certificate89H8Core.score324_26, Erdos23Certificate89H8Core.score324_27]
  decide +kernel

end Erdos23Certificate89H8
