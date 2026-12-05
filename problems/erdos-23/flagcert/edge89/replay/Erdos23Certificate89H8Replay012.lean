import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B12 : Matrix 8 := fromRows 8 #[242, 1, 8, 4, 1, 1, 1, 1]

def tags12_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK12_2 : checkFootprintTags B12 2 tags12_2 = true := by decide +kernel
theorem labelsOK12_2 : checkTagLabels models2 tags12_2 = true := by decide +kernel

def tags12_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (1, [0, 6, 2]), (1, [0, 7, 2]), (1, [0, 4, 3]), (1, [0, 5, 3]), (1, [0, 6, 3]), (1, [0, 7, 3]), (3, [0, 4, 5]), (3, [0, 4, 6]), (3, [0, 4, 7]), (3, [0, 5, 6]), (3, [0, 5, 7]), (3, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK12_3 : checkFootprintTags B12 3 tags12_3 = true := by decide +kernel
theorem labelsOK12_3 : checkTagLabels models3 tags12_3 = true := by decide +kernel

def tags12_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (3, [0, 1, 6, 2]), (3, [0, 1, 7, 2]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (3, [0, 1, 6, 3]), (3, [0, 1, 7, 3]), (11, [0, 1, 4, 5]), (11, [0, 1, 4, 6]), (11, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (11, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (12, [0, 2, 3, 6]), (12, [0, 2, 3, 7]), (3, [0, 4, 5, 2]), (3, [0, 4, 6, 2]), (3, [0, 4, 7, 2]), (3, [0, 5, 6, 2]), (3, [0, 5, 7, 2]), (3, [0, 6, 7, 2]), (3, [0, 4, 5, 3]), (3, [0, 4, 6, 3]), (3, [0, 4, 7, 3]), (3, [0, 5, 6, 3]), (3, [0, 5, 7, 3]), (3, [0, 6, 7, 3]), (11, [0, 4, 5, 6]), (11, [0, 4, 5, 7]), (11, [0, 4, 6, 7]), (11, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK12_4 : checkFootprintTags B12 4 tags12_4 = true := by decide +kernel
theorem labelsOK12_4 : checkTagLabels models4 tags12_4 = true := by decide +kernel

def tags12_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1100, [0, 2, 3, 1, 4, 6]), (1100, [0, 2, 3, 1, 4, 7]), (1100, [0, 2, 3, 1, 5, 6]), (1100, [0, 2, 3, 1, 5, 7]), (1100, [0, 2, 3, 1, 6, 7]), (75, [0, 1, 4, 5, 6, 2]), (75, [0, 1, 4, 5, 7, 2]), (75, [0, 1, 4, 6, 7, 2]), (75, [0, 1, 5, 6, 7, 2]), (75, [0, 1, 4, 5, 6, 3]), (75, [0, 1, 4, 5, 7, 3]), (75, [0, 1, 4, 6, 7, 3]), (75, [0, 1, 5, 6, 7, 3]), (1099, [0, 1, 4, 5, 6, 7]), (1100, [0, 2, 3, 4, 5, 6]), (1100, [0, 2, 3, 4, 5, 7]), (1100, [0, 2, 3, 4, 6, 7]), (1100, [0, 2, 3, 5, 6, 7]), (75, [0, 4, 5, 6, 7, 2]), (75, [0, 4, 5, 6, 7, 3]), (1, [2, 3, 1, 4, 5, 6]), (1, [2, 3, 1, 4, 5, 7]), (1, [2, 3, 1, 4, 6, 7]), (1, [2, 3, 1, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK12_6 : checkFootprintTags B12 6 tags12_6 = true := by decide +kernel
theorem labelsOK12_6 : checkTagLabels models6 tags12_6 = true := by decide +kernel


theorem score12_0 : Erdos23Certificate89H8.block0 B12 = (29691544443415303680000000000000) := by decide +kernel


theorem score12_1 : fastTagged1 B12 tags12_4 + 0 = (45861917967600981926537797632000) := by decide +kernel


theorem score12_2 : Erdos23Certificate89H8.independentPairScore B12 + (tg3 B12 tags12_6 + 0) = (-72516343414269807360000000000000) := by decide +kernel


theorem score12_3 : fastTagged4 B12 tags12_4 + 0 = (-50638164643215038912739517785600) := by decide +kernel


theorem score12_4 : taggedBlock4 B12 tags12_6 = (0) := by decide +kernel


theorem score12_5 : Erdos23Certificate89H8.block5 B12 = (-3708420205781491200000000000000) := by decide +kernel


theorem score12_6 : taggedBlock6 B12 tags12_6 = (0) := by decide +kernel


theorem score12_7 : taggedBlock7 B12 tags12_6 = (0) := by decide +kernel


theorem score12_8 : fastTagged15 B12 tags12_4 + 0 = (0) := by decide +kernel


theorem score12_9 : taggedBlock9 B12 tags12_6 = (0) := by decide +kernel


theorem score12_10 : fastTagged21 B12 tags12_4 + 0 = (0) := by decide +kernel


theorem score12_11 : taggedBlock11 B12 tags12_6 = (9411040735897046400000000000000) := by decide +kernel


theorem score12_12 : taggedBlock12 B12 tags12_6 = (0) := by decide +kernel


theorem score12_13 : fastTagged29 B12 tags12_3 + 0 = (0) := by decide +kernel


theorem score12_14 : fastTagged30 B12 tags12_4 + 0 = (-23924678264421671039680194048000) := by decide +kernel


theorem score12_15 : fastTagged31 B12 tags12_4 + 0 = (81129184409384423037317822630400) := by decide +kernel


theorem score12_16 : taggedBlock16 B12 tags12_6 = (-29506410883929227032248710400000) := by decide +kernel


theorem score12_17 : fastTagged37 B12 tags12_3 + 0 = (37546296931323395814006977184000) := by decide +kernel


theorem score12_18 : taggedBlock18 B12 tags12_6 = (14311872408605587200000000000000) := by decide +kernel


theorem score12_19 : fastTagged43 B12 tags12_4 + 0 = (-105858645487494760226474583552000) := by decide +kernel


theorem score12_20 : taggedBlock20 B12 tags12_6 = (0) := by decide +kernel


theorem score12_21 : fastTagged48 B12 tags12_3 + 0 = (4349269017705685664041466400000) := by decide +kernel


theorem score12_22 : fastTagged49 B12 tags12_2 + 0 = (22758318325027305135005425920000) := by decide +kernel


theorem score12_23 : taggedBlock23 B12 tags12_6 = (0) := by decide +kernel


theorem score12_24 : fastTagged51 B12 tags12_2 + 0 = (-6437966091323568816231600768000) := by decide +kernel


theorem score12_25 : Erdos23Certificate89H8.block25 B12 = (59559764176786325760000000000000) := by decide +kernel


theorem score12_26 : taggedBlock26 B12 tags12_6 = (-5479340529121683840000000000000) := by decide +kernel


theorem score12_27 : Erdos23Certificate89H8.compressedBlock27 B12 = (-6685027099507753920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked12 : score (Erdos23Enumeration.matrix 8 0x208461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B12 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B12 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B12 x y = Erdos23Certificate89H8Core.B12 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B12 symmetric Erdos23Certificate89H8Core.tags12_2  Erdos23Certificate89H8Core.tags12_3  Erdos23Certificate89H8Core.tags12_4  Erdos23Certificate89H8Core.tags12_6
    Erdos23Certificate89H8Core.tagsOK12_2 Erdos23Certificate89H8Core.labelsOK12_2 Erdos23Certificate89H8Core.tagsOK12_3 Erdos23Certificate89H8Core.labelsOK12_3 Erdos23Certificate89H8Core.tagsOK12_4 Erdos23Certificate89H8Core.labelsOK12_4 Erdos23Certificate89H8Core.tagsOK12_6 Erdos23Certificate89H8Core.labelsOK12_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score12_0, Erdos23Certificate89H8Core.score12_1, Erdos23Certificate89H8Core.score12_2, Erdos23Certificate89H8Core.score12_3, Erdos23Certificate89H8Core.score12_4, Erdos23Certificate89H8Core.score12_5, Erdos23Certificate89H8Core.score12_6, Erdos23Certificate89H8Core.score12_7, Erdos23Certificate89H8Core.score12_8, Erdos23Certificate89H8Core.score12_9, Erdos23Certificate89H8Core.score12_10, Erdos23Certificate89H8Core.score12_11, Erdos23Certificate89H8Core.score12_12, Erdos23Certificate89H8Core.score12_13, Erdos23Certificate89H8Core.score12_14, Erdos23Certificate89H8Core.score12_15, Erdos23Certificate89H8Core.score12_16, Erdos23Certificate89H8Core.score12_17, Erdos23Certificate89H8Core.score12_18, Erdos23Certificate89H8Core.score12_19, Erdos23Certificate89H8Core.score12_20, Erdos23Certificate89H8Core.score12_21, Erdos23Certificate89H8Core.score12_22, Erdos23Certificate89H8Core.score12_23, Erdos23Certificate89H8Core.score12_24, Erdos23Certificate89H8Core.score12_25, Erdos23Certificate89H8Core.score12_26, Erdos23Certificate89H8Core.score12_27]
  decide +kernel

end Erdos23Certificate89H8
