import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B38 : Matrix 8 := fromRows 8 #[62, 193, 1, 1, 1, 1, 2, 2]

def tags38_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK38_2 : checkFootprintTags B38 2 tags38_2 = true := by decide +kernel
theorem labelsOK38_2 : checkTagLabels models2 tags38_2 = true := by decide +kernel

def tags38_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (3, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [1, 7, 2]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (1, [1, 7, 3]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [1, 7, 4]), (1, [1, 6, 5]), (1, [1, 7, 5]), (3, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK38_3 : checkFootprintTags B38 3 tags38_3 = true := by decide +kernel
theorem labelsOK38_3 : checkTagLabels models3 tags38_3 = true := by decide +kernel

def tags38_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (13, [0, 1, 7, 2]), (11, [0, 1, 3, 4]), (11, [0, 1, 3, 5]), (13, [0, 1, 6, 3]), (13, [0, 1, 7, 3]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (13, [0, 1, 7, 4]), (13, [0, 1, 6, 5]), (13, [0, 1, 7, 5]), (11, [1, 0, 6, 7]), (11, [0, 2, 3, 4]), (11, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (11, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (11, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (3, [0, 3, 5, 6]), (3, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (1, [1, 6, 2, 3]), (1, [1, 7, 2, 3]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (1, [1, 7, 2, 4]), (1, [1, 6, 2, 5]), (1, [1, 7, 2, 5]), (3, [1, 6, 7, 2]), (0, [1, 3, 4, 5]), (1, [1, 6, 3, 4]), (1, [1, 7, 3, 4]), (1, [1, 6, 3, 5]), (1, [1, 7, 3, 5]), (3, [1, 6, 7, 3]), (1, [1, 6, 4, 5]), (1, [1, 7, 4, 5]), (3, [1, 6, 7, 4]), (3, [1, 6, 7, 5]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK38_4 : checkFootprintTags B38 4 tags38_4 = true := by decide +kernel
theorem labelsOK38_4 : checkTagLabels models4 tags38_4 = true := by decide +kernel

def tags38_6 : List (RootTag 8) := [(1099, [0, 1, 2, 3, 4, 5]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1101, [0, 1, 6, 2, 3, 5]), (1101, [0, 1, 7, 2, 3, 5]), (1109, [0, 1, 6, 7, 2, 3]), (1101, [0, 1, 6, 2, 4, 5]), (1101, [0, 1, 7, 2, 4, 5]), (1109, [0, 1, 6, 7, 2, 4]), (1109, [0, 1, 6, 7, 2, 5]), (1101, [0, 1, 6, 3, 4, 5]), (1101, [0, 1, 7, 3, 4, 5]), (1109, [0, 1, 6, 7, 3, 4]), (1109, [0, 1, 6, 7, 3, 5]), (1109, [0, 1, 6, 7, 4, 5]), (75, [0, 2, 3, 4, 5, 6]), (75, [0, 2, 3, 4, 5, 7]), (11, [0, 2, 3, 4, 6, 7]), (11, [0, 2, 3, 5, 6, 7]), (11, [0, 2, 4, 5, 6, 7]), (11, [0, 3, 4, 5, 6, 7]), (1, [1, 6, 2, 3, 4, 5]), (1, [1, 7, 2, 3, 4, 5]), (3, [1, 6, 7, 2, 3, 4]), (3, [1, 6, 7, 2, 3, 5]), (3, [1, 6, 7, 2, 4, 5]), (3, [1, 6, 7, 3, 4, 5]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK38_6 : checkFootprintTags B38 6 tags38_6 = true := by decide +kernel
theorem labelsOK38_6 : checkTagLabels models6 tags38_6 = true := by decide +kernel


theorem score38_0 : Erdos23Certificate89H8.block0 B38 = (16819487603784391680000000000000) := by decide +kernel


theorem score38_1 : fastTagged1 B38 tags38_4 + 0 = (0) := by decide +kernel


theorem score38_2 : Erdos23Certificate89H8.independentPairScore B38 + (tg3 B38 tags38_6 + 0) = (318632418032397638400000000000000) := by decide +kernel


theorem score38_3 : fastTagged4 B38 tags38_4 + 0 = (10412123598006383488198025018880) := by decide +kernel


theorem score38_4 : taggedBlock4 B38 tags38_6 = (0) := by decide +kernel


theorem score38_5 : Erdos23Certificate89H8.block5 B38 = (-1483368082312596480000000000000) := by decide +kernel


theorem score38_6 : taggedBlock6 B38 tags38_6 = (-25471294161748807680000000000000) := by decide +kernel


theorem score38_7 : taggedBlock7 B38 tags38_6 = (0) := by decide +kernel


theorem score38_8 : fastTagged15 B38 tags38_4 + 0 = (0) := by decide +kernel


theorem score38_9 : taggedBlock9 B38 tags38_6 = (-109288869130003368960000000000000) := by decide +kernel


theorem score38_10 : fastTagged21 B38 tags38_4 + 0 = (-53018468056724484701965906944000) := by decide +kernel


theorem score38_11 : taggedBlock11 B38 tags38_6 = (-38917398953461754880000000000000) := by decide +kernel


theorem score38_12 : taggedBlock12 B38 tags38_6 = (0) := by decide +kernel


theorem score38_13 : fastTagged29 B38 tags38_3 + 0 = (11658788558649744855446439705600) := by decide +kernel


theorem score38_14 : fastTagged30 B38 tags38_4 + 0 = (37654148448437368182292557895680) := by decide +kernel


theorem score38_15 : fastTagged31 B38 tags38_4 + 0 = (25678116277653912140920298388480) := by decide +kernel


theorem score38_16 : taggedBlock16 B38 tags38_6 = (0) := by decide +kernel


theorem score38_17 : fastTagged37 B38 tags38_3 + 0 = (-59376963379335728287737271449600) := by decide +kernel


theorem score38_18 : taggedBlock18 B38 tags38_6 = (-27228655683766817280000000000000) := by decide +kernel


theorem score38_19 : fastTagged43 B38 tags38_4 + 0 = (-47386989127808202518451608140800) := by decide +kernel


theorem score38_20 : taggedBlock20 B38 tags38_6 = (-34594547872179778560000000000000) := by decide +kernel


theorem score38_21 : fastTagged48 B38 tags38_3 + 0 = (-9158693062265457590244316089600) := by decide +kernel


theorem score38_22 : quadFast49 B38 tags38_2 + 0 = (-5285252504352719103019170048000) := by decide +kernel


theorem score38_23 : taggedBlock23 B38 tags38_6 = (0) := by decide +kernel


theorem score38_24 : fastTagged51 B38 tags38_2 + 0 = (-3630695323879839117589159334400) := by decide +kernel


theorem score38_25 : Erdos23Certificate89H8.block25 B38 = (20449466328669928704000000000000) := by decide +kernel


theorem score38_26 : taggedBlock26 B38 tags38_6 = (4093760165435740800000000000000) := by decide +kernel


theorem score38_27 : Erdos23Certificate89H8.compressedBlock27 B38 = (-30686551111005894720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked38 : score (Erdos23Enumeration.matrix 8 0x41044b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B38 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B38 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B38 x y = Erdos23Certificate89H8Core.B38 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B38 symmetric Erdos23Certificate89H8Core.tags38_2  Erdos23Certificate89H8Core.tags38_3  Erdos23Certificate89H8Core.tags38_4  Erdos23Certificate89H8Core.tags38_6
    Erdos23Certificate89H8Core.tagsOK38_2 Erdos23Certificate89H8Core.labelsOK38_2 Erdos23Certificate89H8Core.tagsOK38_3 Erdos23Certificate89H8Core.labelsOK38_3 Erdos23Certificate89H8Core.tagsOK38_4 Erdos23Certificate89H8Core.labelsOK38_4 Erdos23Certificate89H8Core.tagsOK38_6 Erdos23Certificate89H8Core.labelsOK38_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score38_0, Erdos23Certificate89H8Core.score38_1, Erdos23Certificate89H8Core.score38_2, Erdos23Certificate89H8Core.score38_3, Erdos23Certificate89H8Core.score38_4, Erdos23Certificate89H8Core.score38_5, Erdos23Certificate89H8Core.score38_6, Erdos23Certificate89H8Core.score38_7, Erdos23Certificate89H8Core.score38_8, Erdos23Certificate89H8Core.score38_9, Erdos23Certificate89H8Core.score38_10, Erdos23Certificate89H8Core.score38_11, Erdos23Certificate89H8Core.score38_12, Erdos23Certificate89H8Core.score38_13, Erdos23Certificate89H8Core.score38_14, Erdos23Certificate89H8Core.score38_15, Erdos23Certificate89H8Core.score38_16, Erdos23Certificate89H8Core.score38_17, Erdos23Certificate89H8Core.score38_18, Erdos23Certificate89H8Core.score38_19, Erdos23Certificate89H8Core.score38_20, Erdos23Certificate89H8Core.score38_21, Erdos23Certificate89H8Core.score38_22, Erdos23Certificate89H8Core.score38_23, Erdos23Certificate89H8Core.score38_24, Erdos23Certificate89H8Core.score38_25, Erdos23Certificate89H8Core.score38_26, Erdos23Certificate89H8Core.score38_27]
  decide +kernel

end Erdos23Certificate89H8

