import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B336 : Matrix 8 := fromRows 8 #[6, 121, 121, 6, 6, 6, 6, 0]

def tags336_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK336_2 : checkFootprintTags B336 2 tags336_2 = true := by decide +kernel
theorem labelsOK336_2 : checkTagLabels models2 tags336_2 = true := by decide +kernel

def tags336_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK336_3 : checkFootprintTags B336 3 tags336_3 = true := by decide +kernel
theorem labelsOK336_3 : checkTagLabels models3 tags336_3 = true := by decide +kernel

def tags336_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (3, [2, 0, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (30, [1, 2, 3, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (30, [1, 2, 5, 6]), (3, [5, 1, 2, 7]), (3, [6, 1, 2, 7]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (3, [1, 4, 6, 7]), (3, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (11, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (3, [2, 3, 6, 7]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK336_4 : checkFootprintTags B336 4 tags336_4 = true := by decide +kernel
theorem labelsOK336_4 : checkTagLabels models4 tags336_4 = true := by decide +kernel

def tags336_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3294, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (3294, [1, 2, 0, 3, 5, 6]), (222, [1, 2, 0, 3, 5, 7]), (222, [1, 2, 0, 3, 6, 7]), (3294, [1, 2, 0, 4, 5, 6]), (222, [1, 2, 0, 4, 5, 7]), (222, [1, 2, 0, 4, 6, 7]), (222, [1, 2, 0, 5, 6, 7]), (1099, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (75, [1, 0, 3, 4, 6, 7]), (75, [1, 0, 3, 5, 6, 7]), (75, [1, 0, 4, 5, 6, 7]), (1099, [2, 0, 3, 4, 5, 6]), (75, [2, 0, 3, 4, 5, 7]), (75, [2, 0, 3, 4, 6, 7]), (75, [2, 0, 3, 5, 6, 7]), (75, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (3294, [1, 2, 3, 4, 5, 6]), (222, [1, 2, 3, 4, 5, 7]), (222, [1, 2, 3, 4, 6, 7]), (222, [1, 2, 3, 5, 6, 7]), (222, [1, 2, 4, 5, 6, 7]), (75, [1, 3, 4, 5, 6, 7]), (75, [2, 3, 4, 5, 6, 7])]
theorem tagsOK336_6 : checkFootprintTags B336 6 tags336_6 = true := by decide +kernel
theorem labelsOK336_6 : checkTagLabels models6 tags336_6 = true := by decide +kernel


theorem score336_0 : Erdos23Certificate89H8.block0 B336 = (-21796682915108344320000000000000) := by decide +kernel


theorem score336_1 : fastTagged1 B336 tags336_4 + 0 = (0) := by decide +kernel


theorem score336_2 : Erdos23Certificate89H8.independentPairScore B336 + (tg3 B336 tags336_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score336_3 : fastTagged4 B336 tags336_4 + 0 = (41864509848932599105186400937600) := by decide +kernel


theorem score336_4 : taggedBlock4 B336 tags336_6 = (0) := by decide +kernel


theorem score336_5 : Erdos23Certificate89H8.block5 B336 = (-7889931055098892800000000000000) := by decide +kernel


theorem score336_6 : taggedBlock6 B336 tags336_6 = (84533364878749576412816793600000) := by decide +kernel


theorem score336_7 : taggedBlock7 B336 tags336_6 = (0) := by decide +kernel


theorem score336_8 : fastTagged15 B336 tags336_4 + 0 = (-40968069609324895292010615552000) := by decide +kernel


theorem score336_9 : taggedBlock9 B336 tags336_6 = (0) := by decide +kernel


theorem score336_10 : fastTagged21 B336 tags336_4 + 0 = (0) := by decide +kernel


theorem score336_11 : taggedBlock11 B336 tags336_6 = (0) := by decide +kernel


theorem score336_12 : taggedBlock12 B336 tags336_6 = (0) := by decide +kernel


theorem score336_13 : fastTagged29 B336 tags336_3 + 0 = (0) := by decide +kernel


theorem score336_14 : fastTagged30 B336 tags336_4 + 0 = (0) := by decide +kernel


theorem score336_15 : fastTagged31 B336 tags336_4 + 0 = (108143745781430273817617447040000) := by decide +kernel


theorem score336_16 : taggedBlock16 B336 tags336_6 = (0) := by decide +kernel


theorem score336_17 : fastTagged37 B336 tags336_3 + 0 = (85225209464974577023908723456000) := by decide +kernel


theorem score336_18 : taggedBlock18 B336 tags336_6 = (-152280599836616697600000000000000) := by decide +kernel


theorem score336_19 : fastTagged43 B336 tags336_4 + 0 = (-41052154805813612102049821952000) := by decide +kernel


theorem score336_20 : taggedBlock20 B336 tags336_6 = (-29227140824103129600000000000000) := by decide +kernel


theorem score336_21 : fastTagged48 B336 tags336_3 + 0 = (26487752484677323321768765248000) := by decide +kernel


theorem score336_22 : fastTagged49 B336 tags336_2 + 0 = (17564735777103243143104979520000) := by decide +kernel


theorem score336_23 : taggedBlock23 B336 tags336_6 = (0) := by decide +kernel


theorem score336_24 : fastTagged51 B336 tags336_2 + 0 = (1344758745511635525966875904000) := by decide +kernel


theorem score336_25 : Erdos23Certificate89H8.block25 B336 = (9174084541361752320000000000000) := by decide +kernel


theorem score336_26 : taggedBlock26 B336 tags336_6 = (4597607570412447360000000000000) := by decide +kernel


theorem score336_27 : Erdos23Certificate89H8.compressedBlock27 B336 = (-34297095553996302720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked336 : score (Erdos23Enumeration.matrix 8 0x319b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B336 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B336 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B336 x y = Erdos23Certificate89H8Core.B336 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B336 symmetric Erdos23Certificate89H8Core.tags336_2  Erdos23Certificate89H8Core.tags336_3  Erdos23Certificate89H8Core.tags336_4  Erdos23Certificate89H8Core.tags336_6
    Erdos23Certificate89H8Core.tagsOK336_2 Erdos23Certificate89H8Core.labelsOK336_2 Erdos23Certificate89H8Core.tagsOK336_3 Erdos23Certificate89H8Core.labelsOK336_3 Erdos23Certificate89H8Core.tagsOK336_4 Erdos23Certificate89H8Core.labelsOK336_4 Erdos23Certificate89H8Core.tagsOK336_6 Erdos23Certificate89H8Core.labelsOK336_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score336_0, Erdos23Certificate89H8Core.score336_1, Erdos23Certificate89H8Core.score336_2, Erdos23Certificate89H8Core.score336_3, Erdos23Certificate89H8Core.score336_4, Erdos23Certificate89H8Core.score336_5, Erdos23Certificate89H8Core.score336_6, Erdos23Certificate89H8Core.score336_7, Erdos23Certificate89H8Core.score336_8, Erdos23Certificate89H8Core.score336_9, Erdos23Certificate89H8Core.score336_10, Erdos23Certificate89H8Core.score336_11, Erdos23Certificate89H8Core.score336_12, Erdos23Certificate89H8Core.score336_13, Erdos23Certificate89H8Core.score336_14, Erdos23Certificate89H8Core.score336_15, Erdos23Certificate89H8Core.score336_16, Erdos23Certificate89H8Core.score336_17, Erdos23Certificate89H8Core.score336_18, Erdos23Certificate89H8Core.score336_19, Erdos23Certificate89H8Core.score336_20, Erdos23Certificate89H8Core.score336_21, Erdos23Certificate89H8Core.score336_22, Erdos23Certificate89H8Core.score336_23, Erdos23Certificate89H8Core.score336_24, Erdos23Certificate89H8Core.score336_25, Erdos23Certificate89H8Core.score336_26, Erdos23Certificate89H8Core.score336_27]
  decide +kernel

end Erdos23Certificate89H8
