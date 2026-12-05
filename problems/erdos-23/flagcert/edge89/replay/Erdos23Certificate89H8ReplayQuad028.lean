import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B28 : Matrix 8 := fromRows 8 #[18, 33, 8, 4, 65, 130, 16, 32]

def tags28_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK28_2 : checkFootprintTags B28 2 tags28_2 = true := by decide +kernel
theorem labelsOK28_2 : checkTagLabels models2 tags28_2 = true := by decide +kernel

def tags28_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (3, [4, 0, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (1, [4, 6, 1]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (1, [4, 6, 2]), (0, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [4, 6, 3]), (0, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [4, 6, 5]), (1, [5, 7, 4]), (1, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK28_3 : checkFootprintTags B28 3 tags28_3 = true := by decide +kernel
theorem labelsOK28_3 : checkTagLabels models3 tags28_3 = true := by decide +kernel

def tags28_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [1, 0, 5, 2]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [1, 0, 5, 3]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (13, [0, 4, 6, 1]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (13, [1, 5, 7, 0]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (1, [2, 3, 0, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (1, [0, 4, 2, 5]), (3, [4, 0, 6, 2]), (1, [0, 4, 2, 7]), (0, [0, 2, 5, 6]), (1, [5, 7, 0, 2]), (0, [0, 2, 6, 7]), (1, [0, 4, 3, 5]), (3, [4, 0, 6, 3]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (1, [5, 7, 0, 3]), (0, [0, 3, 6, 7]), (3, [4, 0, 6, 5]), (12, [0, 5, 7, 4]), (3, [4, 0, 6, 7]), (1, [5, 7, 0, 6]), (1, [2, 3, 1, 4]), (12, [1, 2, 3, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (1, [1, 5, 2, 4]), (1, [4, 6, 1, 2]), (0, [1, 2, 4, 7]), (1, [1, 5, 2, 6]), (3, [5, 1, 7, 2]), (0, [1, 2, 6, 7]), (1, [1, 5, 3, 4]), (1, [4, 6, 1, 3]), (0, [1, 3, 4, 7]), (1, [1, 5, 3, 6]), (3, [5, 1, 7, 3]), (0, [1, 3, 6, 7]), (12, [1, 4, 6, 5]), (3, [5, 1, 7, 4]), (1, [4, 6, 1, 7]), (3, [5, 1, 7, 6]), (1, [2, 3, 4, 5]), (12, [2, 4, 6, 3]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (12, [2, 5, 7, 3]), (1, [2, 3, 6, 7]), (1, [4, 6, 2, 5]), (1, [5, 7, 2, 4]), (1, [4, 6, 2, 7]), (1, [5, 7, 2, 6]), (1, [4, 6, 3, 5]), (1, [5, 7, 3, 4]), (1, [4, 6, 3, 7]), (1, [5, 7, 3, 6]), (12, [4, 5, 7, 6])]
theorem tagsOK28_4 : checkFootprintTags B28 4 tags28_4 = true := by decide +kernel
theorem labelsOK28_4 : checkTagLabels models4 tags28_4 = true := by decide +kernel

def tags28_6 : List (RootTag 8) := [(1185, [0, 1, 2, 3, 5, 4]), (1185, [0, 4, 2, 3, 6, 1]), (76, [0, 2, 3, 1, 4, 7]), (76, [1, 2, 3, 0, 5, 6]), (1185, [1, 5, 2, 3, 7, 0]), (12, [0, 2, 3, 1, 6, 7]), (86, [1, 4, 0, 6, 5, 2]), (86, [0, 5, 1, 7, 4, 2]), (13, [0, 4, 6, 1, 2, 7]), (13, [1, 5, 7, 0, 2, 6]), (86, [1, 4, 0, 6, 5, 3]), (86, [0, 5, 1, 7, 4, 3]), (13, [0, 4, 6, 1, 3, 7]), (13, [1, 5, 7, 0, 3, 6]), (1196, [4, 5, 1, 0, 7, 6]), (76, [4, 2, 3, 0, 6, 5]), (1184, [0, 2, 5, 7, 3, 4]), (76, [4, 2, 3, 0, 6, 7]), (12, [2, 5, 7, 3, 0, 6]), (76, [4, 5, 7, 0, 6, 2]), (76, [4, 5, 7, 0, 6, 3]), (1184, [1, 2, 4, 6, 3, 5]), (76, [5, 2, 3, 1, 7, 4]), (12, [2, 4, 6, 3, 1, 7]), (76, [5, 2, 3, 1, 7, 6]), (76, [5, 4, 6, 1, 7, 2]), (76, [5, 4, 6, 1, 7, 3]), (1184, [2, 4, 5, 7, 6, 3])]
theorem tagsOK28_6 : checkFootprintTags B28 6 tags28_6 = true := by decide +kernel
theorem labelsOK28_6 : checkTagLabels models6 tags28_6 = true := by decide +kernel


theorem score28_0 : Erdos23Certificate89H8.block0 B28 = (29691544443415303680000000000000) := by decide +kernel


theorem score28_1 : fastTagged1 B28 tags28_4 + 0 = (-3006894569107066679009916541440) := by decide +kernel


theorem score28_2 : Erdos23Certificate89H8.independentPairScore B28 + (tg3 B28 tags28_6 + 0) = (13981416753187724598391411008000) := by decide +kernel


theorem score28_3 : fastTagged4 B28 tags28_4 + 0 = (1862800667806621291899051538560) := by decide +kernel


theorem score28_4 : taggedBlock4 B28 tags28_6 = (0) := by decide +kernel


theorem score28_5 : Erdos23Certificate89H8.block5 B28 = (0) := by decide +kernel


theorem score28_6 : taggedBlock6 B28 tags28_6 = (-41406957967588514790144384960000) := by decide +kernel


theorem score28_7 : taggedBlock7 B28 tags28_6 = (0) := by decide +kernel


theorem score28_8 : fastTagged15 B28 tags28_4 + 0 = (0) := by decide +kernel


theorem score28_9 : taggedBlock9 B28 tags28_6 = (-5711366250448911360000000000000) := by decide +kernel


theorem score28_10 : fastTagged21 B28 tags28_4 + 0 = (-919811967922508522530932426240) := by decide +kernel


theorem score28_11 : taggedBlock11 B28 tags28_6 = (0) := by decide +kernel


theorem score28_12 : taggedBlock12 B28 tags28_6 = (9200240973179315077031310528000) := by decide +kernel


theorem score28_13 : fastTagged29 B28 tags28_3 + 0 = (-661294743496916309244982425600) := by decide +kernel


theorem score28_14 : fastTagged30 B28 tags28_4 + 0 = (-8976199095967550273461967270400) := by decide +kernel


theorem score28_15 : fastTagged31 B28 tags28_4 + 0 = (0) := by decide +kernel


theorem score28_16 : taggedBlock16 B28 tags28_6 = (50778180520452443520000000000000) := by decide +kernel


theorem score28_17 : fastTagged37 B28 tags28_3 + 0 = (-17580865858459018726456621036800) := by decide +kernel


theorem score28_18 : taggedBlock18 B28 tags28_6 = (0) := by decide +kernel


theorem score28_19 : fastTagged43 B28 tags28_4 + 0 = (896922004583378959207944768000) := by decide +kernel


theorem score28_20 : taggedBlock20 B28 tags28_6 = (0) := by decide +kernel


theorem score28_21 : fastTagged48 B28 tags28_3 + 0 = (-2591746760109594559763983507200) := by decide +kernel


theorem score28_22 : quadFast49 B28 tags28_2 + 0 = (-966415591639225839970748736000) := by decide +kernel


theorem score28_23 : taggedBlock23 B28 tags28_6 = (0) := by decide +kernel


theorem score28_24 : fastTagged51 B28 tags28_2 + 0 = (-2057799827184832831945991731200) := by decide +kernel


theorem score28_25 : Erdos23Certificate89H8.block25 B28 = (-26433706879667501568000000000000) := by decide +kernel


theorem score28_26 : taggedBlock26 B28 tags28_6 = (0) := by decide +kernel


theorem score28_27 : Erdos23Certificate89H8.compressedBlock27 B28 = (3780303374695921920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked28 : score (Erdos23Enumeration.matrix 8 0x4080861) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B28 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B28 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B28 x y = Erdos23Certificate89H8Core.B28 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B28 symmetric Erdos23Certificate89H8Core.tags28_2  Erdos23Certificate89H8Core.tags28_3  Erdos23Certificate89H8Core.tags28_4  Erdos23Certificate89H8Core.tags28_6
    Erdos23Certificate89H8Core.tagsOK28_2 Erdos23Certificate89H8Core.labelsOK28_2 Erdos23Certificate89H8Core.tagsOK28_3 Erdos23Certificate89H8Core.labelsOK28_3 Erdos23Certificate89H8Core.tagsOK28_4 Erdos23Certificate89H8Core.labelsOK28_4 Erdos23Certificate89H8Core.tagsOK28_6 Erdos23Certificate89H8Core.labelsOK28_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score28_0, Erdos23Certificate89H8Core.score28_1, Erdos23Certificate89H8Core.score28_2, Erdos23Certificate89H8Core.score28_3, Erdos23Certificate89H8Core.score28_4, Erdos23Certificate89H8Core.score28_5, Erdos23Certificate89H8Core.score28_6, Erdos23Certificate89H8Core.score28_7, Erdos23Certificate89H8Core.score28_8, Erdos23Certificate89H8Core.score28_9, Erdos23Certificate89H8Core.score28_10, Erdos23Certificate89H8Core.score28_11, Erdos23Certificate89H8Core.score28_12, Erdos23Certificate89H8Core.score28_13, Erdos23Certificate89H8Core.score28_14, Erdos23Certificate89H8Core.score28_15, Erdos23Certificate89H8Core.score28_16, Erdos23Certificate89H8Core.score28_17, Erdos23Certificate89H8Core.score28_18, Erdos23Certificate89H8Core.score28_19, Erdos23Certificate89H8Core.score28_20, Erdos23Certificate89H8Core.score28_21, Erdos23Certificate89H8Core.score28_22, Erdos23Certificate89H8Core.score28_23, Erdos23Certificate89H8Core.score28_24, Erdos23Certificate89H8Core.score28_25, Erdos23Certificate89H8Core.score28_26, Erdos23Certificate89H8Core.score28_27]
  decide +kernel

end Erdos23Certificate89H8

