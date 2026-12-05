import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B16 : Matrix 8 := fromRows 8 #[50, 193, 8, 4, 1, 1, 2, 2]

def tags16_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK16_2 : checkFootprintTags B16 2 tags16_2 = true := by decide +kernel
theorem labelsOK16_2 : checkTagLabels models2 tags16_2 = true := by decide +kernel

def tags16_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [1, 7, 2]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (1, [1, 7, 3]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [1, 7, 4]), (1, [1, 6, 5]), (1, [1, 7, 5]), (3, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK16_3 : checkFootprintTags B16 3 tags16_3 = true := by decide +kernel
theorem labelsOK16_3 : checkTagLabels models3 tags16_3 = true := by decide +kernel

def tags16_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (3, [1, 0, 6, 2]), (3, [1, 0, 7, 2]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (3, [1, 0, 6, 3]), (3, [1, 0, 7, 3]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (13, [0, 1, 7, 4]), (13, [0, 1, 6, 5]), (13, [0, 1, 7, 5]), (11, [1, 0, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (3, [0, 4, 5, 2]), (1, [0, 4, 2, 6]), (1, [0, 4, 2, 7]), (1, [0, 5, 2, 6]), (1, [0, 5, 2, 7]), (0, [0, 2, 6, 7]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (12, [1, 2, 3, 6]), (12, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (1, [1, 7, 2, 4]), (1, [1, 6, 2, 5]), (1, [1, 7, 2, 5]), (3, [1, 6, 7, 2]), (0, [1, 3, 4, 5]), (1, [1, 6, 3, 4]), (1, [1, 7, 3, 4]), (1, [1, 6, 3, 5]), (1, [1, 7, 3, 5]), (3, [1, 6, 7, 3]), (1, [1, 6, 4, 5]), (1, [1, 7, 4, 5]), (3, [1, 6, 7, 4]), (3, [1, 6, 7, 5]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK16_4 : checkFootprintTags B16 4 tags16_4 = true := by decide +kernel
theorem labelsOK16_4 : checkTagLabels models4 tags16_4 = true := by decide +kernel

def tags16_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1185, [0, 1, 2, 3, 6, 4]), (1185, [0, 1, 2, 3, 7, 4]), (1185, [0, 1, 2, 3, 6, 5]), (1185, [0, 1, 2, 3, 7, 5]), (1100, [1, 2, 3, 0, 6, 7]), (77, [0, 1, 6, 4, 5, 2]), (77, [0, 1, 7, 4, 5, 2]), (77, [1, 0, 4, 6, 7, 2]), (77, [1, 0, 5, 6, 7, 2]), (77, [0, 1, 6, 4, 5, 3]), (77, [0, 1, 7, 4, 5, 3]), (77, [1, 0, 4, 6, 7, 3]), (77, [1, 0, 5, 6, 7, 3]), (1109, [0, 1, 6, 7, 4, 5]), (76, [0, 2, 3, 4, 5, 6]), (76, [0, 2, 3, 4, 5, 7]), (12, [0, 2, 3, 4, 6, 7]), (12, [0, 2, 3, 5, 6, 7]), (3, [0, 4, 5, 2, 6, 7]), (3, [0, 4, 5, 3, 6, 7]), (12, [1, 2, 3, 6, 4, 5]), (12, [1, 2, 3, 7, 4, 5]), (76, [1, 2, 3, 6, 7, 4]), (76, [1, 2, 3, 6, 7, 5]), (3, [1, 6, 7, 2, 4, 5]), (3, [1, 6, 7, 3, 4, 5]), (1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK16_6 : checkFootprintTags B16 6 tags16_6 = true := by decide +kernel
theorem labelsOK16_6 : checkTagLabels models6 tags16_6 = true := by decide +kernel


theorem score16_0 : Erdos23Certificate89H8.block0 B16 = (29691544443415303680000000000000) := by decide +kernel


theorem score16_1 : fastTagged1 B16 tags16_4 + 0 = (-638783709357976377767764093440) := by decide +kernel


theorem score16_2 : Erdos23Certificate89H8.independentPairScore B16 + (tg3 B16 tags16_6 + 0) = (0) := by decide +kernel


theorem score16_3 : fastTagged4 B16 tags16_4 + 0 = (-9599101551078503601841063852800) := by decide +kernel


theorem score16_4 : taggedBlock4 B16 tags16_6 = (0) := by decide +kernel


theorem score16_5 : Erdos23Certificate89H8.block5 B16 = (-741684041156298240000000000000) := by decide +kernel


theorem score16_6 : taggedBlock6 B16 tags16_6 = (-66814592901938037744052760064000) := by decide +kernel


theorem score16_7 : taggedBlock7 B16 tags16_6 = (0) := by decide +kernel


theorem score16_8 : fastTagged15 B16 tags16_4 + 0 = (0) := by decide +kernel


theorem score16_9 : taggedBlock9 B16 tags16_6 = (35330538390702952320000000000000) := by decide +kernel


theorem score16_10 : fastTagged21 B16 tags16_4 + 0 = (-19025730018676068409040929505280) := by decide +kernel


theorem score16_11 : taggedBlock11 B16 tags16_6 = (148202100659682115200000000000000) := by decide +kernel


theorem score16_12 : taggedBlock12 B16 tags16_6 = (0) := by decide +kernel


theorem score16_13 : fastTagged29 B16 tags16_3 + 0 = (-4519949286229485817811930150400) := by decide +kernel


theorem score16_14 : fastTagged30 B16 tags16_4 + 0 = (-14219865504663126216599103114240) := by decide +kernel


theorem score16_15 : fastTagged31 B16 tags16_4 + 0 = (8109776279151040418546319075840) := by decide +kernel


theorem score16_16 : taggedBlock16 B16 tags16_6 = (-4454958679352395800192794880000) := by decide +kernel


theorem score16_17 : fastTagged37 B16 tags16_3 + 0 = (-19243270571320297816614128505600) := by decide +kernel


theorem score16_18 : taggedBlock18 B16 tags16_6 = (0) := by decide +kernel


theorem score16_19 : fastTagged43 B16 tags16_4 + 0 = (-24165684016136026925614308541440) := by decide +kernel


theorem score16_20 : taggedBlock20 B16 tags16_6 = (-43198458404694405120000000000000) := by decide +kernel


theorem score16_21 : fastTagged48 B16 tags16_3 + 0 = (-10769698509180358292467319443200) := by decide +kernel


theorem score16_22 : fastTagged49 B16 tags16_2 + 0 = (-7890855679710094196664776448000) := by decide +kernel


theorem score16_23 : taggedBlock23 B16 tags16_6 = (0) := by decide +kernel


theorem score16_24 : fastTagged51 B16 tags16_2 + 0 = (4008726730468826764576685337600) := by decide +kernel


theorem score16_25 : Erdos23Certificate89H8.block25 B16 = (759723312179462400000000000000) := by decide +kernel


theorem score16_26 : taggedBlock26 B16 tags16_6 = (0) := by decide +kernel


theorem score16_27 : Erdos23Certificate89H8.compressedBlock27 B16 = (-936750778792899840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked16 : score (Erdos23Enumeration.matrix 8 0x410461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B16 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B16 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B16 x y = Erdos23Certificate89H8Core.B16 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B16 symmetric Erdos23Certificate89H8Core.tags16_2  Erdos23Certificate89H8Core.tags16_3  Erdos23Certificate89H8Core.tags16_4  Erdos23Certificate89H8Core.tags16_6
    Erdos23Certificate89H8Core.tagsOK16_2 Erdos23Certificate89H8Core.labelsOK16_2 Erdos23Certificate89H8Core.tagsOK16_3 Erdos23Certificate89H8Core.labelsOK16_3 Erdos23Certificate89H8Core.tagsOK16_4 Erdos23Certificate89H8Core.labelsOK16_4 Erdos23Certificate89H8Core.tagsOK16_6 Erdos23Certificate89H8Core.labelsOK16_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score16_0, Erdos23Certificate89H8Core.score16_1, Erdos23Certificate89H8Core.score16_2, Erdos23Certificate89H8Core.score16_3, Erdos23Certificate89H8Core.score16_4, Erdos23Certificate89H8Core.score16_5, Erdos23Certificate89H8Core.score16_6, Erdos23Certificate89H8Core.score16_7, Erdos23Certificate89H8Core.score16_8, Erdos23Certificate89H8Core.score16_9, Erdos23Certificate89H8Core.score16_10, Erdos23Certificate89H8Core.score16_11, Erdos23Certificate89H8Core.score16_12, Erdos23Certificate89H8Core.score16_13, Erdos23Certificate89H8Core.score16_14, Erdos23Certificate89H8Core.score16_15, Erdos23Certificate89H8Core.score16_16, Erdos23Certificate89H8Core.score16_17, Erdos23Certificate89H8Core.score16_18, Erdos23Certificate89H8Core.score16_19, Erdos23Certificate89H8Core.score16_20, Erdos23Certificate89H8Core.score16_21, Erdos23Certificate89H8Core.score16_22, Erdos23Certificate89H8Core.score16_23, Erdos23Certificate89H8Core.score16_24, Erdos23Certificate89H8Core.score16_25, Erdos23Certificate89H8Core.score16_26, Erdos23Certificate89H8Core.score16_27]
  decide +kernel

end Erdos23Certificate89H8
