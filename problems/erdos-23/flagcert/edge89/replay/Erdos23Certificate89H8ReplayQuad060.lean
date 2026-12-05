import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B60 : Matrix 8 := fromRows 8 #[14, 17, 33, 65, 2, 4, 8, 0]

def tags60_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK60_2 : checkFootprintTags B60 2 tags60_2 = true := by decide +kernel
theorem labelsOK60_2 : checkTagLabels models2 tags60_2 = true := by decide +kernel

def tags60_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (3, [3, 0, 6]), (1, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [2, 5, 1]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 4, 3]), (0, [1, 3, 5]), (1, [3, 6, 1]), (0, [1, 3, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (1, [2, 5, 3]), (1, [3, 6, 2]), (0, [2, 3, 7]), (1, [2, 5, 4]), (0, [2, 4, 6]), (0, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [3, 6, 4]), (0, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK60_3 : checkFootprintTags B60 3 tags60_3 = true := by decide +kernel
theorem labelsOK60_3 : checkTagLabels models3 tags60_3 = true := by decide +kernel

def tags60_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (13, [0, 1, 4, 2]), (13, [0, 2, 5, 1]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 4, 3]), (3, [0, 1, 3, 5]), (13, [0, 3, 6, 1]), (3, [0, 1, 3, 7]), (3, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (13, [0, 2, 5, 3]), (13, [0, 3, 6, 2]), (3, [0, 2, 3, 7]), (3, [2, 0, 5, 4]), (1, [0, 2, 4, 6]), (1, [0, 2, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (1, [0, 2, 6, 7]), (1, [0, 3, 4, 5]), (3, [3, 0, 6, 4]), (1, [0, 3, 4, 7]), (3, [3, 0, 6, 5]), (1, [0, 3, 5, 7]), (3, [3, 0, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [1, 4, 2, 3]), (1, [2, 5, 1, 3]), (1, [3, 6, 1, 2]), (0, [1, 2, 3, 7]), (12, [1, 2, 5, 4]), (1, [1, 4, 2, 6]), (1, [1, 4, 2, 7]), (1, [2, 5, 1, 6]), (1, [2, 5, 1, 7]), (0, [1, 2, 6, 7]), (1, [1, 4, 3, 5]), (12, [1, 3, 6, 4]), (1, [1, 4, 3, 7]), (1, [3, 6, 1, 5]), (0, [1, 3, 5, 7]), (1, [3, 6, 1, 7]), (1, [1, 4, 5, 6]), (1, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 5, 3, 4]), (1, [3, 6, 2, 4]), (0, [2, 3, 4, 7]), (12, [2, 3, 6, 5]), (1, [2, 5, 3, 7]), (1, [3, 6, 2, 7]), (1, [2, 5, 4, 6]), (1, [2, 5, 4, 7]), (0, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 6, 4, 5]), (0, [3, 4, 5, 7]), (1, [3, 6, 4, 7]), (1, [3, 6, 5, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK60_4 : checkFootprintTags B60 4 tags60_4 = true := by decide +kernel
theorem labelsOK60_4 : checkTagLabels models4 tags60_4 = true := by decide +kernel

def tags60_6 : List (RootTag 8) := [(1187, [0, 1, 2, 5, 4, 3]), (1187, [0, 1, 3, 6, 4, 2]), (77, [0, 1, 4, 2, 3, 7]), (1187, [0, 2, 3, 6, 5, 1]), (77, [0, 2, 5, 1, 3, 7]), (77, [0, 3, 6, 1, 2, 7]), (86, [1, 2, 0, 5, 4, 6]), (86, [1, 2, 0, 5, 4, 7]), (13, [0, 1, 4, 2, 6, 7]), (13, [0, 2, 5, 1, 6, 7]), (86, [1, 3, 0, 6, 4, 5]), (13, [0, 1, 4, 3, 5, 7]), (86, [1, 3, 0, 6, 4, 7]), (13, [0, 3, 6, 1, 5, 7]), (3, [1, 0, 4, 5, 6, 7]), (86, [2, 3, 0, 6, 5, 4]), (13, [0, 2, 5, 3, 4, 7]), (13, [0, 3, 6, 2, 4, 7]), (86, [2, 3, 0, 6, 5, 7]), (3, [2, 0, 5, 4, 6, 7]), (3, [3, 0, 6, 4, 5, 7]), (1184, [1, 2, 3, 6, 5, 4]), (12, [1, 2, 5, 4, 3, 7]), (12, [1, 3, 6, 4, 2, 7]), (12, [2, 3, 6, 5, 1, 7]), (12, [1, 2, 5, 4, 6, 7]), (12, [1, 3, 6, 4, 5, 7]), (12, [2, 3, 6, 5, 4, 7])]
theorem tagsOK60_6 : checkFootprintTags B60 6 tags60_6 = true := by decide +kernel
theorem labelsOK60_6 : checkTagLabels models6 tags60_6 = true := by decide +kernel


theorem score60_0 : Erdos23Certificate89H8.block0 B60 = (29691544443415303680000000000000) := by decide +kernel


theorem score60_1 : fastTagged1 B60 tags60_4 + 0 = (-8089552880266841962215302862720) := by decide +kernel


theorem score60_2 : Erdos23Certificate89H8.independentPairScore B60 + (tg3 B60 tags60_6 + 0) = (-6970304564355148378286701392000) := by decide +kernel


theorem score60_3 : fastTagged4 B60 tags60_4 + 0 = (1206139627667383547451686493120) := by decide +kernel


theorem score60_4 : taggedBlock4 B60 tags60_6 = (0) := by decide +kernel


theorem score60_5 : Erdos23Certificate89H8.block5 B60 = (-185421010289074560000000000000) := by decide +kernel


theorem score60_6 : taggedBlock6 B60 tags60_6 = (-37941444309551553366038460864000) := by decide +kernel


theorem score60_7 : taggedBlock7 B60 tags60_6 = (0) := by decide +kernel


theorem score60_8 : fastTagged15 B60 tags60_4 + 0 = (0) := by decide +kernel


theorem score60_9 : taggedBlock9 B60 tags60_6 = (-14738152904719675200000000000000) := by decide +kernel


theorem score60_10 : fastTagged21 B60 tags60_4 + 0 = (2300775669863678146156910323200) := by decide +kernel


theorem score60_11 : taggedBlock11 B60 tags60_6 = (0) := by decide +kernel


theorem score60_12 : taggedBlock12 B60 tags60_6 = (0) := by decide +kernel


theorem score60_13 : fastTagged29 B60 tags60_3 + 0 = (4513977529491752453626429334400) := by decide +kernel


theorem score60_14 : fastTagged30 B60 tags60_4 + 0 = (-13309707708585006800884213340160) := by decide +kernel


theorem score60_15 : fastTagged31 B60 tags60_4 + 0 = (-1576363589176161200309540110080) := by decide +kernel


theorem score60_16 : taggedBlock16 B60 tags60_6 = (0) := by decide +kernel


theorem score60_17 : fastTagged37 B60 tags60_3 + 0 = (-1869025092952337908449567552000) := by decide +kernel


theorem score60_18 : taggedBlock18 B60 tags60_6 = (-6914900630148920640000000000000) := by decide +kernel


theorem score60_19 : fastTagged43 B60 tags60_4 + 0 = (59382658448027303938656423402240) := by decide +kernel


theorem score60_20 : taggedBlock20 B60 tags60_6 = (-16045520702337181440000000000000) := by decide +kernel


theorem score60_21 : fastTagged48 B60 tags60_3 + 0 = (4314787119330569783468014694400) := by decide +kernel


theorem score60_22 : quadFast49 B60 tags60_2 + 0 = (834355243787817525473345184000) := by decide +kernel


theorem score60_23 : taggedBlock23 B60 tags60_6 = (0) := by decide +kernel


theorem score60_24 : fastTagged51 B60 tags60_2 + 0 = (136595307657235059971611257600) := by decide +kernel


theorem score60_25 : Erdos23Certificate89H8.block25 B60 = (-1685130089519834496000000000000) := by decide +kernel


theorem score60_26 : taggedBlock26 B60 tags60_6 = (0) := by decide +kernel


theorem score60_27 : Erdos23Certificate89H8.compressedBlock27 B60 = (6803025845213505600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked60 : score (Erdos23Enumeration.matrix 8 0x4108b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B60 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B60 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B60 x y = Erdos23Certificate89H8Core.B60 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B60 symmetric Erdos23Certificate89H8Core.tags60_2  Erdos23Certificate89H8Core.tags60_3  Erdos23Certificate89H8Core.tags60_4  Erdos23Certificate89H8Core.tags60_6
    Erdos23Certificate89H8Core.tagsOK60_2 Erdos23Certificate89H8Core.labelsOK60_2 Erdos23Certificate89H8Core.tagsOK60_3 Erdos23Certificate89H8Core.labelsOK60_3 Erdos23Certificate89H8Core.tagsOK60_4 Erdos23Certificate89H8Core.labelsOK60_4 Erdos23Certificate89H8Core.tagsOK60_6 Erdos23Certificate89H8Core.labelsOK60_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score60_0, Erdos23Certificate89H8Core.score60_1, Erdos23Certificate89H8Core.score60_2, Erdos23Certificate89H8Core.score60_3, Erdos23Certificate89H8Core.score60_4, Erdos23Certificate89H8Core.score60_5, Erdos23Certificate89H8Core.score60_6, Erdos23Certificate89H8Core.score60_7, Erdos23Certificate89H8Core.score60_8, Erdos23Certificate89H8Core.score60_9, Erdos23Certificate89H8Core.score60_10, Erdos23Certificate89H8Core.score60_11, Erdos23Certificate89H8Core.score60_12, Erdos23Certificate89H8Core.score60_13, Erdos23Certificate89H8Core.score60_14, Erdos23Certificate89H8Core.score60_15, Erdos23Certificate89H8Core.score60_16, Erdos23Certificate89H8Core.score60_17, Erdos23Certificate89H8Core.score60_18, Erdos23Certificate89H8Core.score60_19, Erdos23Certificate89H8Core.score60_20, Erdos23Certificate89H8Core.score60_21, Erdos23Certificate89H8Core.score60_22, Erdos23Certificate89H8Core.score60_23, Erdos23Certificate89H8Core.score60_24, Erdos23Certificate89H8Core.score60_25, Erdos23Certificate89H8Core.score60_26, Erdos23Certificate89H8Core.score60_27]
  decide +kernel

end Erdos23Certificate89H8

