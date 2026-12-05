import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B339 : Matrix 8 := fromRows 8 #[6, 249, 249, 6, 6, 6, 6, 6]

def tags339_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK339_2 : checkFootprintTags B339 2 tags339_2 = true := by decide +kernel
theorem labelsOK339_2 : checkTagLabels models2 tags339_2 = true := by decide +kernel

def tags339_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (3, [6, 1, 2]), (3, [7, 1, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (3, [1, 4, 7]), (3, [1, 5, 6]), (3, [1, 5, 7]), (3, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [2, 3, 6]), (3, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (3, [2, 4, 7]), (3, [2, 5, 6]), (3, [2, 5, 7]), (3, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK339_3 : checkFootprintTags B339 3 tags339_3 = true := by decide +kernel
theorem labelsOK339_3 : checkTagLabels models3 tags339_3 = true := by decide +kernel

def tags339_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (30, [0, 7, 1, 2]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (11, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (11, [1, 0, 5, 7]), (11, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (11, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (11, [2, 0, 5, 7]), (11, [2, 0, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (30, [1, 2, 3, 6]), (30, [1, 2, 3, 7]), (30, [1, 2, 4, 5]), (30, [1, 2, 4, 6]), (30, [1, 2, 4, 7]), (30, [1, 2, 5, 6]), (30, [1, 2, 5, 7]), (30, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (11, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (11, [1, 4, 5, 7]), (11, [1, 4, 6, 7]), (11, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (11, [2, 3, 4, 6]), (11, [2, 3, 4, 7]), (11, [2, 3, 5, 6]), (11, [2, 3, 5, 7]), (11, [2, 3, 6, 7]), (11, [2, 4, 5, 6]), (11, [2, 4, 5, 7]), (11, [2, 4, 6, 7]), (11, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK339_4 : checkFootprintTags B339 4 tags339_4 = true := by decide +kernel
theorem labelsOK339_4 : checkTagLabels models4 tags339_4 = true := by decide +kernel

def tags339_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3294, [1, 2, 0, 3, 4, 6]), (3294, [1, 2, 0, 3, 4, 7]), (3294, [1, 2, 0, 3, 5, 6]), (3294, [1, 2, 0, 3, 5, 7]), (3294, [1, 2, 0, 3, 6, 7]), (3294, [1, 2, 0, 4, 5, 6]), (3294, [1, 2, 0, 4, 5, 7]), (3294, [1, 2, 0, 4, 6, 7]), (3294, [1, 2, 0, 5, 6, 7]), (1099, [1, 0, 3, 4, 5, 6]), (1099, [1, 0, 3, 4, 5, 7]), (1099, [1, 0, 3, 4, 6, 7]), (1099, [1, 0, 3, 5, 6, 7]), (1099, [1, 0, 4, 5, 6, 7]), (1099, [2, 0, 3, 4, 5, 6]), (1099, [2, 0, 3, 4, 5, 7]), (1099, [2, 0, 3, 4, 6, 7]), (1099, [2, 0, 3, 5, 6, 7]), (1099, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (3294, [1, 2, 3, 4, 5, 6]), (3294, [1, 2, 3, 4, 5, 7]), (3294, [1, 2, 3, 4, 6, 7]), (3294, [1, 2, 3, 5, 6, 7]), (3294, [1, 2, 4, 5, 6, 7]), (1099, [1, 3, 4, 5, 6, 7]), (1099, [2, 3, 4, 5, 6, 7])]
theorem tagsOK339_6 : checkFootprintTags B339 6 tags339_6 = true := by decide +kernel
theorem labelsOK339_6 : checkTagLabels models6 tags339_6 = true := by decide +kernel


theorem score339_0 : Erdos23Certificate89H8.block0 B339 = (-47540796594370168320000000000000) := by decide +kernel


theorem score339_1 : fastTagged1 B339 tags339_4 + 0 = (0) := by decide +kernel


theorem score339_2 : Erdos23Certificate89H8.independentPairScore B339 + (tg3 B339 tags339_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score339_3 : fastTagged4 B339 tags339_4 + 0 = (53549342875907627947063602105600) := by decide +kernel


theorem score339_4 : taggedBlock4 B339 tags339_6 = (0) := by decide +kernel


theorem score339_5 : Erdos23Certificate89H8.block5 B339 = (-8363021698634803200000000000000) := by decide +kernel


theorem score339_6 : taggedBlock6 B339 tags339_6 = (0) := by decide +kernel


theorem score339_7 : taggedBlock7 B339 tags339_6 = (0) := by decide +kernel


theorem score339_8 : fastTagged15 B339 tags339_4 + 0 = (122115624474105517412500801920000) := by decide +kernel


theorem score339_9 : taggedBlock9 B339 tags339_6 = (0) := by decide +kernel


theorem score339_10 : fastTagged21 B339 tags339_4 + 0 = (0) := by decide +kernel


theorem score339_11 : taggedBlock11 B339 tags339_6 = (0) := by decide +kernel


theorem score339_12 : taggedBlock12 B339 tags339_6 = (0) := by decide +kernel


theorem score339_13 : fastTagged29 B339 tags339_3 + 0 = (0) := by decide +kernel


theorem score339_14 : fastTagged30 B339 tags339_4 + 0 = (0) := by decide +kernel


theorem score339_15 : fastTagged31 B339 tags339_4 + 0 = (-64490328611691700194462053376000) := by decide +kernel


theorem score339_16 : taggedBlock16 B339 tags339_6 = (0) := by decide +kernel


theorem score339_17 : fastTagged37 B339 tags339_3 + 0 = (0) := by decide +kernel


theorem score339_18 : taggedBlock18 B339 tags339_6 = (0) := by decide +kernel


theorem score339_19 : fastTagged43 B339 tags339_4 + 0 = (0) := by decide +kernel


theorem score339_20 : taggedBlock20 B339 tags339_6 = (-97149691915085779200000000000000) := by decide +kernel


theorem score339_21 : fastTagged48 B339 tags339_3 + 0 = (18045909674354593011743421120000) := by decide +kernel


theorem score339_22 : fastTagged49 B339 tags339_2 + 0 = (0) := by decide +kernel


theorem score339_23 : taggedBlock23 B339 tags339_6 = (0) := by decide +kernel


theorem score339_24 : fastTagged51 B339 tags339_2 + 0 = (50365506761194212134316000000000) := by decide +kernel


theorem score339_25 : Erdos23Certificate89H8.block25 B339 = (71552905470969753600000000000000) := by decide +kernel


theorem score339_26 : taggedBlock26 B339 tags339_6 = (-108831039474968616960000000000000) := by decide +kernel


theorem score339_27 : Erdos23Certificate89H8.compressedBlock27 B339 = (-49622454122037793920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked339 : score (Erdos23Enumeration.matrix 8 0xc319b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B339 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B339 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B339 x y = Erdos23Certificate89H8Core.B339 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B339 symmetric Erdos23Certificate89H8Core.tags339_2  Erdos23Certificate89H8Core.tags339_3  Erdos23Certificate89H8Core.tags339_4  Erdos23Certificate89H8Core.tags339_6
    Erdos23Certificate89H8Core.tagsOK339_2 Erdos23Certificate89H8Core.labelsOK339_2 Erdos23Certificate89H8Core.tagsOK339_3 Erdos23Certificate89H8Core.labelsOK339_3 Erdos23Certificate89H8Core.tagsOK339_4 Erdos23Certificate89H8Core.labelsOK339_4 Erdos23Certificate89H8Core.tagsOK339_6 Erdos23Certificate89H8Core.labelsOK339_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score339_0, Erdos23Certificate89H8Core.score339_1, Erdos23Certificate89H8Core.score339_2, Erdos23Certificate89H8Core.score339_3, Erdos23Certificate89H8Core.score339_4, Erdos23Certificate89H8Core.score339_5, Erdos23Certificate89H8Core.score339_6, Erdos23Certificate89H8Core.score339_7, Erdos23Certificate89H8Core.score339_8, Erdos23Certificate89H8Core.score339_9, Erdos23Certificate89H8Core.score339_10, Erdos23Certificate89H8Core.score339_11, Erdos23Certificate89H8Core.score339_12, Erdos23Certificate89H8Core.score339_13, Erdos23Certificate89H8Core.score339_14, Erdos23Certificate89H8Core.score339_15, Erdos23Certificate89H8Core.score339_16, Erdos23Certificate89H8Core.score339_17, Erdos23Certificate89H8Core.score339_18, Erdos23Certificate89H8Core.score339_19, Erdos23Certificate89H8Core.score339_20, Erdos23Certificate89H8Core.score339_21, Erdos23Certificate89H8Core.score339_22, Erdos23Certificate89H8Core.score339_23, Erdos23Certificate89H8Core.score339_24, Erdos23Certificate89H8Core.score339_25, Erdos23Certificate89H8Core.score339_26, Erdos23Certificate89H8Core.score339_27]
  decide +kernel

end Erdos23Certificate89H8
