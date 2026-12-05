import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B43 : Matrix 8 := fromRows 8 #[30, 225, 1, 1, 1, 2, 2, 2]

def tags43_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK43_2 : checkFootprintTags B43 2 tags43_2 = true := by decide +kernel
theorem labelsOK43_2 : checkTagLabels models2 tags43_2 = true := by decide +kernel

def tags43_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [1, 6, 2]), (1, [1, 7, 2]), (0, [1, 3, 4]), (1, [1, 5, 3]), (1, [1, 6, 3]), (1, [1, 7, 3]), (1, [1, 5, 4]), (1, [1, 6, 4]), (1, [1, 7, 4]), (3, [1, 5, 6]), (3, [1, 5, 7]), (3, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK43_3 : checkFootprintTags B43 3 tags43_3 = true := by decide +kernel
theorem labelsOK43_3 : checkTagLabels models3 tags43_3 = true := by decide +kernel

def tags43_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 1, 6, 2]), (13, [0, 1, 7, 2]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (13, [0, 1, 6, 3]), (13, [0, 1, 7, 3]), (13, [0, 1, 5, 4]), (13, [0, 1, 6, 4]), (13, [0, 1, 7, 4]), (11, [1, 0, 5, 6]), (11, [1, 0, 5, 7]), (11, [1, 0, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (3, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (1, [1, 6, 2, 3]), (1, [1, 7, 2, 3]), (1, [1, 5, 2, 4]), (1, [1, 6, 2, 4]), (1, [1, 7, 2, 4]), (3, [1, 5, 6, 2]), (3, [1, 5, 7, 2]), (3, [1, 6, 7, 2]), (1, [1, 5, 3, 4]), (1, [1, 6, 3, 4]), (1, [1, 7, 3, 4]), (3, [1, 5, 6, 3]), (3, [1, 5, 7, 3]), (3, [1, 6, 7, 3]), (3, [1, 5, 6, 4]), (3, [1, 5, 7, 4]), (3, [1, 6, 7, 4]), (11, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK43_4 : checkFootprintTags B43 4 tags43_4 = true := by decide +kernel
theorem labelsOK43_4 : checkTagLabels models4 tags43_4 = true := by decide +kernel

def tags43_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1109, [0, 1, 5, 6, 2, 3]), (1109, [0, 1, 5, 7, 2, 3]), (1109, [0, 1, 6, 7, 2, 3]), (1109, [0, 1, 5, 6, 2, 4]), (1109, [0, 1, 5, 7, 2, 4]), (1109, [0, 1, 6, 7, 2, 4]), (1101, [1, 0, 2, 5, 6, 7]), (1109, [0, 1, 5, 6, 3, 4]), (1109, [0, 1, 5, 7, 3, 4]), (1109, [0, 1, 6, 7, 3, 4]), (1101, [1, 0, 3, 5, 6, 7]), (1101, [1, 0, 4, 5, 6, 7]), (11, [0, 2, 3, 4, 5, 6]), (11, [0, 2, 3, 4, 5, 7]), (11, [0, 2, 3, 4, 6, 7]), (3, [0, 2, 3, 5, 6, 7]), (3, [0, 2, 4, 5, 6, 7]), (3, [0, 3, 4, 5, 6, 7]), (3, [1, 5, 6, 2, 3, 4]), (3, [1, 5, 7, 2, 3, 4]), (3, [1, 6, 7, 2, 3, 4]), (11, [1, 5, 6, 7, 2, 3]), (11, [1, 5, 6, 7, 2, 4]), (11, [1, 5, 6, 7, 3, 4]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK43_6 : checkFootprintTags B43 6 tags43_6 = true := by decide +kernel
theorem labelsOK43_6 : checkTagLabels models6 tags43_6 = true := by decide +kernel


theorem score43_0 : Erdos23Certificate89H8.block0 B43 = (16819487603784391680000000000000) := by decide +kernel


theorem score43_1 : fastTagged1 B43 tags43_4 + 0 = (0) := by decide +kernel


theorem score43_2 : Erdos23Certificate89H8.independentPairScore B43 + (tg3 B43 tags43_6 + 0) = (318632418032397638400000000000000) := by decide +kernel


theorem score43_3 : fastTagged4 B43 tags43_4 + 0 = (9582343093433381186800822734720) := by decide +kernel


theorem score43_4 : taggedBlock4 B43 tags43_6 = (0) := by decide +kernel


theorem score43_5 : Erdos23Certificate89H8.block5 B43 = (-1112526061734447360000000000000) := by decide +kernel


theorem score43_6 : taggedBlock6 B43 tags43_6 = (-38939644779007674240000000000000) := by decide +kernel


theorem score43_7 : taggedBlock7 B43 tags43_6 = (0) := by decide +kernel


theorem score43_8 : fastTagged15 B43 tags43_4 + 0 = (0) := by decide +kernel


theorem score43_9 : taggedBlock9 B43 tags43_6 = (-163933303695005053440000000000000) := by decide +kernel


theorem score43_10 : fastTagged21 B43 tags43_4 + 0 = (114988713613881515838572616714240) := by decide +kernel


theorem score43_11 : taggedBlock11 B43 tags43_6 = (-36815667356304144000000000000000) := by decide +kernel


theorem score43_12 : taggedBlock12 B43 tags43_6 = (0) := by decide +kernel


theorem score43_13 : fastTagged29 B43 tags43_3 + 0 = (5198865878778500638346442220800) := by decide +kernel


theorem score43_14 : fastTagged30 B43 tags43_4 + 0 = (-112515179623615368626147314744320) := by decide +kernel


theorem score43_15 : fastTagged31 B43 tags43_4 + 0 = (1584125834237971973960652748800) := by decide +kernel


theorem score43_16 : taggedBlock16 B43 tags43_6 = (0) := by decide +kernel


theorem score43_17 : fastTagged37 B43 tags43_3 + 0 = (-51132673679055796487874339417600) := by decide +kernel


theorem score43_18 : taggedBlock18 B43 tags43_6 = (0) := by decide +kernel


theorem score43_19 : fastTagged43 B43 tags43_4 + 0 = (27351972103646363959896538982400) := by decide +kernel


theorem score43_20 : taggedBlock20 B43 tags43_6 = (-25945910904134833920000000000000) := by decide +kernel


theorem score43_21 : fastTagged48 B43 tags43_3 + 0 = (-21192493809213168448793069606400) := by decide +kernel


theorem score43_22 : quadFast49 B43 tags43_2 + 0 = (-13602325286075986220326828416000) := by decide +kernel


theorem score43_23 : taggedBlock23 B43 tags43_6 = (0) := by decide +kernel


theorem score43_24 : fastTagged51 B43 tags43_2 + 0 = (-588365053254292469117746291200) := by decide +kernel


theorem score43_25 : Erdos23Certificate89H8.block25 B43 = (5643748332166855680000000000000) := by decide +kernel


theorem score43_26 : taggedBlock26 B43 tags43_6 = (0) := by decide +kernel


theorem score43_27 : Erdos23Certificate89H8.compressedBlock27 B43 = (-34179096808290551040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked43 : score (Erdos23Enumeration.matrix 8 0x41084b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B43 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B43 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B43 x y = Erdos23Certificate89H8Core.B43 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B43 symmetric Erdos23Certificate89H8Core.tags43_2  Erdos23Certificate89H8Core.tags43_3  Erdos23Certificate89H8Core.tags43_4  Erdos23Certificate89H8Core.tags43_6
    Erdos23Certificate89H8Core.tagsOK43_2 Erdos23Certificate89H8Core.labelsOK43_2 Erdos23Certificate89H8Core.tagsOK43_3 Erdos23Certificate89H8Core.labelsOK43_3 Erdos23Certificate89H8Core.tagsOK43_4 Erdos23Certificate89H8Core.labelsOK43_4 Erdos23Certificate89H8Core.tagsOK43_6 Erdos23Certificate89H8Core.labelsOK43_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score43_0, Erdos23Certificate89H8Core.score43_1, Erdos23Certificate89H8Core.score43_2, Erdos23Certificate89H8Core.score43_3, Erdos23Certificate89H8Core.score43_4, Erdos23Certificate89H8Core.score43_5, Erdos23Certificate89H8Core.score43_6, Erdos23Certificate89H8Core.score43_7, Erdos23Certificate89H8Core.score43_8, Erdos23Certificate89H8Core.score43_9, Erdos23Certificate89H8Core.score43_10, Erdos23Certificate89H8Core.score43_11, Erdos23Certificate89H8Core.score43_12, Erdos23Certificate89H8Core.score43_13, Erdos23Certificate89H8Core.score43_14, Erdos23Certificate89H8Core.score43_15, Erdos23Certificate89H8Core.score43_16, Erdos23Certificate89H8Core.score43_17, Erdos23Certificate89H8Core.score43_18, Erdos23Certificate89H8Core.score43_19, Erdos23Certificate89H8Core.score43_20, Erdos23Certificate89H8Core.score43_21, Erdos23Certificate89H8Core.score43_22, Erdos23Certificate89H8Core.score43_23, Erdos23Certificate89H8Core.score43_24, Erdos23Certificate89H8Core.score43_25, Erdos23Certificate89H8Core.score43_26, Erdos23Certificate89H8Core.score43_27]
  decide +kernel

end Erdos23Certificate89H8

