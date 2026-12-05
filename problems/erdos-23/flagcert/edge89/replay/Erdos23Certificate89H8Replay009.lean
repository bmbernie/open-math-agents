import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B9 : Matrix 8 := fromRows 8 #[18, 1, 8, 4, 1, 0, 0, 0]

def tags9_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK9_2 : checkFootprintTags B9 2 tags9_2 = true := by decide +kernel
theorem labelsOK9_2 : checkTagLabels models2 tags9_2 = true := by decide +kernel

def tags9_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK9_3 : checkFootprintTags B9 3 tags9_3 = true := by decide +kernel
theorem labelsOK9_3 : checkTagLabels models3 tags9_3 = true := by decide +kernel

def tags9_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (1, [0, 1, 2, 5]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (1, [0, 1, 3, 5]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (3, [0, 1, 4, 5]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (1, [2, 3, 0, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (1, [0, 4, 2, 5]), (1, [0, 4, 2, 6]), (1, [0, 4, 2, 7]), (0, [0, 2, 5, 6]), (0, [0, 2, 5, 7]), (0, [0, 2, 6, 7]), (1, [0, 4, 3, 5]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK9_4 : checkFootprintTags B9 4 tags9_4 = true := by decide +kernel
theorem labelsOK9_4 : checkTagLabels models4 tags9_4 = true := by decide +kernel

def tags9_6 : List (RootTag 8) := [(76, [0, 2, 3, 1, 4, 5]), (76, [0, 2, 3, 1, 4, 6]), (76, [0, 2, 3, 1, 4, 7]), (12, [0, 2, 3, 1, 5, 6]), (12, [0, 2, 3, 1, 5, 7]), (12, [0, 2, 3, 1, 6, 7]), (3, [0, 1, 4, 2, 5, 6]), (3, [0, 1, 4, 2, 5, 7]), (3, [0, 1, 4, 2, 6, 7]), (1, [0, 1, 2, 5, 6, 7]), (3, [0, 1, 4, 3, 5, 6]), (3, [0, 1, 4, 3, 5, 7]), (3, [0, 1, 4, 3, 6, 7]), (1, [0, 1, 3, 5, 6, 7]), (3, [0, 1, 4, 5, 6, 7]), (12, [0, 2, 3, 4, 5, 6]), (12, [0, 2, 3, 4, 5, 7]), (12, [0, 2, 3, 4, 6, 7]), (1, [2, 3, 0, 5, 6, 7]), (1, [0, 4, 2, 5, 6, 7]), (1, [0, 4, 3, 5, 6, 7]), (1, [2, 3, 1, 4, 5, 6]), (1, [2, 3, 1, 4, 5, 7]), (1, [2, 3, 1, 4, 6, 7]), (1, [2, 3, 1, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK9_6 : checkFootprintTags B9 6 tags9_6 = true := by decide +kernel
theorem labelsOK9_6 : checkTagLabels models6 tags9_6 = true := by decide +kernel


theorem score9_0 : Erdos23Certificate89H8.block0 B9 = (68307714962308039680000000000000) := by decide +kernel


theorem score9_1 : fastTagged1 B9 tags9_4 + 0 = (3717266982849426183940490112000) := by decide +kernel


theorem score9_2 : Erdos23Certificate89H8.independentPairScore B9 + (tg3 B9 tags9_6 + 0) = (-72516343414269807360000000000000) := by decide +kernel


theorem score9_3 : fastTagged4 B9 tags9_4 + 0 = (3208253966746379308456825674240) := by decide +kernel


theorem score9_4 : taggedBlock4 B9 tags9_6 = (0) := by decide +kernel


theorem score9_5 : Erdos23Certificate89H8.block5 B9 = (0) := by decide +kernel


theorem score9_6 : taggedBlock6 B9 tags9_6 = (-69110311910848409647715201856000) := by decide +kernel


theorem score9_7 : taggedBlock7 B9 tags9_6 = (0) := by decide +kernel


theorem score9_8 : fastTagged15 B9 tags9_4 + 0 = (0) := by decide +kernel


theorem score9_9 : taggedBlock9 B9 tags9_6 = (0) := by decide +kernel


theorem score9_10 : fastTagged21 B9 tags9_4 + 0 = (0) := by decide +kernel


theorem score9_11 : taggedBlock11 B9 tags9_6 = (105677004024546514560000000000000) := by decide +kernel


theorem score9_12 : taggedBlock12 B9 tags9_6 = (0) := by decide +kernel


theorem score9_13 : fastTagged29 B9 tags9_3 + 0 = (0) := by decide +kernel


theorem score9_14 : fastTagged30 B9 tags9_4 + 0 = (-1133679659645271295572527635200) := by decide +kernel


theorem score9_15 : fastTagged31 B9 tags9_4 + 0 = (0) := by decide +kernel


theorem score9_16 : taggedBlock16 B9 tags9_6 = (-13529218482934640640000000000000) := by decide +kernel


theorem score9_17 : fastTagged37 B9 tags9_3 + 0 = (-9190136818093142673495600451200) := by decide +kernel


theorem score9_18 : taggedBlock18 B9 tags9_6 = (0) := by decide +kernel


theorem score9_19 : fastTagged43 B9 tags9_4 + 0 = (24463505101509558927655365611520) := by decide +kernel


theorem score9_20 : taggedBlock20 B9 tags9_6 = (0) := by decide +kernel


theorem score9_21 : fastTagged48 B9 tags9_3 + 0 = (3943949258024381025571578134400) := by decide +kernel


theorem score9_22 : fastTagged49 B9 tags9_2 + 0 = (284919803298368751985940160000) := by decide +kernel


theorem score9_23 : taggedBlock23 B9 tags9_6 = (0) := by decide +kernel


theorem score9_24 : fastTagged51 B9 tags9_2 + 0 = (211087995565238805095647488000) := by decide +kernel


theorem score9_25 : Erdos23Certificate89H8.block25 B9 = (-97310343167115281280000000000000) := by decide +kernel


theorem score9_26 : taggedBlock26 B9 tags9_6 = (0) := by decide +kernel


theorem score9_27 : Erdos23Certificate89H8.compressedBlock27 B9 = (52848235783785214080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked9 : score (Erdos23Enumeration.matrix 8 0x61) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B9 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B9 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B9 x y = Erdos23Certificate89H8Core.B9 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B9 symmetric Erdos23Certificate89H8Core.tags9_2  Erdos23Certificate89H8Core.tags9_3  Erdos23Certificate89H8Core.tags9_4  Erdos23Certificate89H8Core.tags9_6
    Erdos23Certificate89H8Core.tagsOK9_2 Erdos23Certificate89H8Core.labelsOK9_2 Erdos23Certificate89H8Core.tagsOK9_3 Erdos23Certificate89H8Core.labelsOK9_3 Erdos23Certificate89H8Core.tagsOK9_4 Erdos23Certificate89H8Core.labelsOK9_4 Erdos23Certificate89H8Core.tagsOK9_6 Erdos23Certificate89H8Core.labelsOK9_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score9_0, Erdos23Certificate89H8Core.score9_1, Erdos23Certificate89H8Core.score9_2, Erdos23Certificate89H8Core.score9_3, Erdos23Certificate89H8Core.score9_4, Erdos23Certificate89H8Core.score9_5, Erdos23Certificate89H8Core.score9_6, Erdos23Certificate89H8Core.score9_7, Erdos23Certificate89H8Core.score9_8, Erdos23Certificate89H8Core.score9_9, Erdos23Certificate89H8Core.score9_10, Erdos23Certificate89H8Core.score9_11, Erdos23Certificate89H8Core.score9_12, Erdos23Certificate89H8Core.score9_13, Erdos23Certificate89H8Core.score9_14, Erdos23Certificate89H8Core.score9_15, Erdos23Certificate89H8Core.score9_16, Erdos23Certificate89H8Core.score9_17, Erdos23Certificate89H8Core.score9_18, Erdos23Certificate89H8Core.score9_19, Erdos23Certificate89H8Core.score9_20, Erdos23Certificate89H8Core.score9_21, Erdos23Certificate89H8Core.score9_22, Erdos23Certificate89H8Core.score9_23, Erdos23Certificate89H8Core.score9_24, Erdos23Certificate89H8Core.score9_25, Erdos23Certificate89H8Core.score9_26, Erdos23Certificate89H8Core.score9_27]
  decide +kernel

end Erdos23Certificate89H8
