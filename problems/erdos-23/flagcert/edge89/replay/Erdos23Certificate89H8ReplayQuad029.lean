import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B29 : Matrix 8 := fromRows 8 #[18, 1, 40, 4, 1, 4, 0, 0]

def tags29_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK29_2 : checkFootprintTags B29 2 tags29_2 = true := by decide +kernel
theorem labelsOK29_2 : checkTagLabels models2 tags29_2 = true := by decide +kernel

def tags29_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [2, 5, 0]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [2, 5, 1]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 5, 4]), (0, [2, 4, 6]), (0, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK29_3 : checkFootprintTags B29 3 tags29_3 = true := by decide +kernel
theorem labelsOK29_3 : checkTagLabels models3 tags29_3 = true := by decide +kernel

def tags29_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (12, [0, 2, 5, 1]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (1, [0, 1, 3, 5]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (3, [0, 1, 4, 5]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (3, [2, 3, 5, 0]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (12, [0, 2, 5, 4]), (1, [0, 4, 2, 6]), (1, [0, 4, 2, 7]), (1, [2, 5, 0, 6]), (1, [2, 5, 0, 7]), (0, [0, 2, 6, 7]), (1, [0, 4, 3, 5]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (3, [2, 3, 5, 1]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (1, [2, 5, 1, 4]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (1, [2, 5, 1, 6]), (1, [2, 5, 1, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (3, [2, 3, 5, 4]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (1, [2, 5, 4, 6]), (1, [2, 5, 4, 7]), (0, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK29_4 : checkFootprintTags B29 4 tags29_4 = true := by decide +kernel
theorem labelsOK29_4 : checkTagLabels models4 tags29_4 = true := by decide +kernel

def tags29_6 : List (RootTag 8) := [(1108, [0, 2, 3, 5, 1, 4]), (76, [0, 2, 3, 1, 4, 6]), (76, [0, 2, 3, 1, 4, 7]), (76, [2, 0, 1, 3, 5, 6]), (76, [2, 0, 1, 3, 5, 7]), (12, [0, 2, 3, 1, 6, 7]), (76, [0, 2, 5, 1, 4, 6]), (76, [0, 2, 5, 1, 4, 7]), (3, [0, 1, 4, 2, 6, 7]), (12, [0, 2, 5, 1, 6, 7]), (3, [0, 1, 4, 3, 5, 6]), (3, [0, 1, 4, 3, 5, 7]), (3, [0, 1, 4, 3, 6, 7]), (1, [0, 1, 3, 5, 6, 7]), (3, [0, 1, 4, 5, 6, 7]), (76, [2, 0, 4, 3, 5, 6]), (76, [2, 0, 4, 3, 5, 7]), (12, [0, 2, 3, 4, 6, 7]), (3, [2, 3, 5, 0, 6, 7]), (12, [0, 2, 5, 4, 6, 7]), (1, [0, 4, 3, 5, 6, 7]), (3, [2, 3, 5, 1, 4, 6]), (3, [2, 3, 5, 1, 4, 7]), (1, [2, 3, 1, 4, 6, 7]), (3, [2, 3, 5, 1, 6, 7]), (1, [2, 5, 1, 4, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (3, [2, 3, 5, 4, 6, 7])]
theorem tagsOK29_6 : checkFootprintTags B29 6 tags29_6 = true := by decide +kernel
theorem labelsOK29_6 : checkTagLabels models6 tags29_6 = true := by decide +kernel


theorem score29_0 : Erdos23Certificate89H8.block0 B29 = (55435658122677127680000000000000) := by decide +kernel


theorem score29_1 : fastTagged1 B29 tags29_4 + 0 = (3279427191416128258724813844480) := by decide +kernel


theorem score29_2 : Erdos23Certificate89H8.independentPairScore B29 + (tg3 B29 tags29_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score29_3 : fastTagged4 B29 tags29_4 + 0 = (17683251273435456836406201457920) := by decide +kernel


theorem score29_4 : taggedBlock4 B29 tags29_6 = (0) := by decide +kernel


theorem score29_5 : Erdos23Certificate89H8.block5 B29 = (0) := by decide +kernel


theorem score29_6 : taggedBlock6 B29 tags29_6 = (93041675239712550327141580800000) := by decide +kernel


theorem score29_7 : taggedBlock7 B29 tags29_6 = (0) := by decide +kernel


theorem score29_8 : fastTagged15 B29 tags29_4 + 0 = (0) := by decide +kernel


theorem score29_9 : taggedBlock9 B29 tags29_6 = (0) := by decide +kernel


theorem score29_10 : fastTagged21 B29 tags29_4 + 0 = (0) := by decide +kernel


theorem score29_11 : taggedBlock11 B29 tags29_6 = (-90627116700445615268788271616000) := by decide +kernel


theorem score29_12 : taggedBlock12 B29 tags29_6 = (0) := by decide +kernel


theorem score29_13 : fastTagged29 B29 tags29_3 + 0 = (0) := by decide +kernel


theorem score29_14 : fastTagged30 B29 tags29_4 + 0 = (30932434481513913265143180810240) := by decide +kernel


theorem score29_15 : fastTagged31 B29 tags29_4 + 0 = (0) := by decide +kernel


theorem score29_16 : taggedBlock16 B29 tags29_6 = (-23516009358092697600000000000000) := by decide +kernel


theorem score29_17 : fastTagged37 B29 tags29_3 + 0 = (-18086817778171514196489403200000) := by decide +kernel


theorem score29_18 : taggedBlock18 B29 tags29_6 = (0) := by decide +kernel


theorem score29_19 : fastTagged43 B29 tags29_4 + 0 = (23597319000404269626276534382080) := by decide +kernel


theorem score29_20 : taggedBlock20 B29 tags29_6 = (0) := by decide +kernel


theorem score29_21 : fastTagged48 B29 tags29_3 + 0 = (3758464130298751881222425548800) := by decide +kernel


theorem score29_22 : quadFast49 B29 tags29_2 + 0 = (617499314690914137623758848000) := by decide +kernel


theorem score29_23 : taggedBlock23 B29 tags29_6 = (0) := by decide +kernel


theorem score29_24 : fastTagged51 B29 tags29_2 + 0 = (422175991130477610191294976000) := by decide +kernel


theorem score29_25 : Erdos23Certificate89H8.block25 B29 = (-64862926376347072512000000000000) := by decide +kernel


theorem score29_26 : taggedBlock26 B29 tags29_6 = (0) := by decide +kernel


theorem score29_27 : Erdos23Certificate89H8.compressedBlock27 B29 = (25351632359603827200000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked29 : score (Erdos23Enumeration.matrix 8 0x1061) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B29 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B29 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B29 x y = Erdos23Certificate89H8Core.B29 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B29 symmetric Erdos23Certificate89H8Core.tags29_2  Erdos23Certificate89H8Core.tags29_3  Erdos23Certificate89H8Core.tags29_4  Erdos23Certificate89H8Core.tags29_6
    Erdos23Certificate89H8Core.tagsOK29_2 Erdos23Certificate89H8Core.labelsOK29_2 Erdos23Certificate89H8Core.tagsOK29_3 Erdos23Certificate89H8Core.labelsOK29_3 Erdos23Certificate89H8Core.tagsOK29_4 Erdos23Certificate89H8Core.labelsOK29_4 Erdos23Certificate89H8Core.tagsOK29_6 Erdos23Certificate89H8Core.labelsOK29_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score29_0, Erdos23Certificate89H8Core.score29_1, Erdos23Certificate89H8Core.score29_2, Erdos23Certificate89H8Core.score29_3, Erdos23Certificate89H8Core.score29_4, Erdos23Certificate89H8Core.score29_5, Erdos23Certificate89H8Core.score29_6, Erdos23Certificate89H8Core.score29_7, Erdos23Certificate89H8Core.score29_8, Erdos23Certificate89H8Core.score29_9, Erdos23Certificate89H8Core.score29_10, Erdos23Certificate89H8Core.score29_11, Erdos23Certificate89H8Core.score29_12, Erdos23Certificate89H8Core.score29_13, Erdos23Certificate89H8Core.score29_14, Erdos23Certificate89H8Core.score29_15, Erdos23Certificate89H8Core.score29_16, Erdos23Certificate89H8Core.score29_17, Erdos23Certificate89H8Core.score29_18, Erdos23Certificate89H8Core.score29_19, Erdos23Certificate89H8Core.score29_20, Erdos23Certificate89H8Core.score29_21, Erdos23Certificate89H8Core.score29_22, Erdos23Certificate89H8Core.score29_23, Erdos23Certificate89H8Core.score29_24, Erdos23Certificate89H8Core.score29_25, Erdos23Certificate89H8Core.score29_26, Erdos23Certificate89H8Core.score29_27]
  decide +kernel

end Erdos23Certificate89H8

