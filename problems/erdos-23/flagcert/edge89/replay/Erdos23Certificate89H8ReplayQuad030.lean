import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B30 : Matrix 8 := fromRows 8 #[6, 1, 1, 0, 0, 0, 0, 0]

def tags30_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK30_2 : checkFootprintTags B30 2 tags30_2 = true := by decide +kernel
theorem labelsOK30_2 : checkTagLabels models2 tags30_2 = true := by decide +kernel

def tags30_3 : List (RootTag 8) := [(3, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK30_3 : checkFootprintTags B30 3 tags30_3 = true := by decide +kernel
theorem labelsOK30_3 : checkTagLabels models3 tags30_3 = true := by decide +kernel

def tags30_4 : List (RootTag 8) := [(3, [0, 1, 2, 3]), (3, [0, 1, 2, 4]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (1, [0, 1, 3, 4]), (1, [0, 1, 3, 5]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (1, [0, 2, 3, 4]), (1, [0, 2, 3, 5]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (1, [0, 2, 4, 5]), (1, [0, 2, 4, 6]), (1, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK30_4 : checkFootprintTags B30 4 tags30_4 = true := by decide +kernel
theorem labelsOK30_4 : checkTagLabels models4 tags30_4 = true := by decide +kernel

def tags30_6 : List (RootTag 8) := [(3, [0, 1, 2, 3, 4, 5]), (3, [0, 1, 2, 3, 4, 6]), (3, [0, 1, 2, 3, 4, 7]), (3, [0, 1, 2, 3, 5, 6]), (3, [0, 1, 2, 3, 5, 7]), (3, [0, 1, 2, 3, 6, 7]), (3, [0, 1, 2, 4, 5, 6]), (3, [0, 1, 2, 4, 5, 7]), (3, [0, 1, 2, 4, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (1, [0, 1, 3, 4, 5, 6]), (1, [0, 1, 3, 4, 5, 7]), (1, [0, 1, 3, 4, 6, 7]), (1, [0, 1, 3, 5, 6, 7]), (1, [0, 1, 4, 5, 6, 7]), (1, [0, 2, 3, 4, 5, 6]), (1, [0, 2, 3, 4, 5, 7]), (1, [0, 2, 3, 4, 6, 7]), (1, [0, 2, 3, 5, 6, 7]), (1, [0, 2, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (0, [1, 2, 3, 4, 5, 6]), (0, [1, 2, 3, 4, 5, 7]), (0, [1, 2, 3, 4, 6, 7]), (0, [1, 2, 3, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK30_6 : checkFootprintTags B30 6 tags30_6 = true := by decide +kernel
theorem labelsOK30_6 : checkTagLabels models6 tags30_6 = true := by decide +kernel


theorem score30_0 : Erdos23Certificate89H8.block0 B30 = (81179771801938951680000000000000) := by decide +kernel


theorem score30_1 : fastTagged1 B30 tags30_4 + 0 = (0) := by decide +kernel


theorem score30_2 : Erdos23Certificate89H8.independentPairScore B30 + (tg3 B30 tags30_6 + 0) = (377963971734982026240000000000000) := by decide +kernel


theorem score30_3 : fastTagged4 B30 tags30_4 + 0 = (12033481966389874276852059648000) := by decide +kernel


theorem score30_4 : taggedBlock4 B30 tags30_6 = (0) := by decide +kernel


theorem score30_5 : Erdos23Certificate89H8.block5 B30 = (0) := by decide +kernel


theorem score30_6 : taggedBlock6 B30 tags30_6 = (-93733578335211091200000000000000) := by decide +kernel


theorem score30_7 : taggedBlock7 B30 tags30_6 = (0) := by decide +kernel


theorem score30_8 : fastTagged15 B30 tags30_4 + 0 = (0) := by decide +kernel


theorem score30_9 : taggedBlock9 B30 tags30_6 = (0) := by decide +kernel


theorem score30_10 : fastTagged21 B30 tags30_4 + 0 = (0) := by decide +kernel


theorem score30_11 : taggedBlock11 B30 tags30_6 = (-283621656046903574400000000000000) := by decide +kernel


theorem score30_12 : taggedBlock12 B30 tags30_6 = (0) := by decide +kernel


theorem score30_13 : fastTagged29 B30 tags30_3 + 0 = (0) := by decide +kernel


theorem score30_14 : fastTagged30 B30 tags30_4 + 0 = (-118268212111374050509654176768000) := by decide +kernel


theorem score30_15 : fastTagged31 B30 tags30_4 + 0 = (0) := by decide +kernel


theorem score30_16 : taggedBlock16 B30 tags30_6 = (0) := by decide +kernel


theorem score30_17 : fastTagged37 B30 tags30_3 + 0 = (-23349737971991790776041865856000) := by decide +kernel


theorem score30_18 : taggedBlock18 B30 tags30_6 = (0) := by decide +kernel


theorem score30_19 : fastTagged43 B30 tags30_4 + 0 = (51156732165140837865671129088000) := by decide +kernel


theorem score30_20 : taggedBlock20 B30 tags30_6 = (0) := by decide +kernel


theorem score30_21 : fastTagged48 B30 tags30_3 + 0 = (-3143915870571242142671721888000) := by decide +kernel


theorem score30_22 : quadFast49 B30 tags30_2 + 0 = (2806003216441007437302423360000) := by decide +kernel


theorem score30_23 : taggedBlock23 B30 tags30_6 = (0) := by decide +kernel


theorem score30_24 : fastTagged51 B30 tags30_2 + 0 = (211087995565238805095647488000) := by decide +kernel


theorem score30_25 : Erdos23Certificate89H8.block25 B30 = (-112026807859330425600000000000000) := by decide +kernel


theorem score30_26 : taggedBlock26 B30 tags30_6 = (0) := by decide +kernel


theorem score30_27 : Erdos23Certificate89H8.compressedBlock27 B30 = (108658746827864513280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked30 : score (Erdos23Enumeration.matrix 8 0x3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B30 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B30 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B30 x y = Erdos23Certificate89H8Core.B30 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B30 symmetric Erdos23Certificate89H8Core.tags30_2  Erdos23Certificate89H8Core.tags30_3  Erdos23Certificate89H8Core.tags30_4  Erdos23Certificate89H8Core.tags30_6
    Erdos23Certificate89H8Core.tagsOK30_2 Erdos23Certificate89H8Core.labelsOK30_2 Erdos23Certificate89H8Core.tagsOK30_3 Erdos23Certificate89H8Core.labelsOK30_3 Erdos23Certificate89H8Core.tagsOK30_4 Erdos23Certificate89H8Core.labelsOK30_4 Erdos23Certificate89H8Core.tagsOK30_6 Erdos23Certificate89H8Core.labelsOK30_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score30_0, Erdos23Certificate89H8Core.score30_1, Erdos23Certificate89H8Core.score30_2, Erdos23Certificate89H8Core.score30_3, Erdos23Certificate89H8Core.score30_4, Erdos23Certificate89H8Core.score30_5, Erdos23Certificate89H8Core.score30_6, Erdos23Certificate89H8Core.score30_7, Erdos23Certificate89H8Core.score30_8, Erdos23Certificate89H8Core.score30_9, Erdos23Certificate89H8Core.score30_10, Erdos23Certificate89H8Core.score30_11, Erdos23Certificate89H8Core.score30_12, Erdos23Certificate89H8Core.score30_13, Erdos23Certificate89H8Core.score30_14, Erdos23Certificate89H8Core.score30_15, Erdos23Certificate89H8Core.score30_16, Erdos23Certificate89H8Core.score30_17, Erdos23Certificate89H8Core.score30_18, Erdos23Certificate89H8Core.score30_19, Erdos23Certificate89H8Core.score30_20, Erdos23Certificate89H8Core.score30_21, Erdos23Certificate89H8Core.score30_22, Erdos23Certificate89H8Core.score30_23, Erdos23Certificate89H8Core.score30_24, Erdos23Certificate89H8Core.score30_25, Erdos23Certificate89H8Core.score30_26, Erdos23Certificate89H8Core.score30_27]
  decide +kernel

end Erdos23Certificate89H8

