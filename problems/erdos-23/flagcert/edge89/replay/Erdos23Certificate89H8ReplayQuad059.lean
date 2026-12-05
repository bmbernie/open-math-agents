import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B59 : Matrix 8 := fromRows 8 #[14, 17, 33, 1, 2, 4, 0, 0]

def tags59_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK59_2 : checkFootprintTags B59 2 tags59_2 = true := by decide +kernel
theorem labelsOK59_2 : checkTagLabels models2 tags59_2 = true := by decide +kernel

def tags59_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [2, 5, 1]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 5, 4]), (0, [2, 4, 6]), (0, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK59_3 : checkFootprintTags B59 3 tags59_3 = true := by decide +kernel
theorem labelsOK59_3 : checkTagLabels models3 tags59_3 = true := by decide +kernel

def tags59_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (13, [0, 1, 4, 2]), (13, [0, 2, 5, 1]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 4, 3]), (3, [0, 1, 3, 5]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (3, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (13, [0, 2, 5, 3]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (3, [2, 0, 5, 4]), (1, [0, 2, 4, 6]), (1, [0, 2, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (1, [0, 2, 6, 7]), (1, [0, 3, 4, 5]), (1, [0, 3, 4, 6]), (1, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [1, 4, 2, 3]), (1, [2, 5, 1, 3]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (12, [1, 2, 5, 4]), (1, [1, 4, 2, 6]), (1, [1, 4, 2, 7]), (1, [2, 5, 1, 6]), (1, [2, 5, 1, 7]), (0, [1, 2, 6, 7]), (1, [1, 4, 3, 5]), (1, [1, 4, 3, 6]), (1, [1, 4, 3, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (1, [1, 4, 5, 6]), (1, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 5, 3, 4]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (1, [2, 5, 3, 6]), (1, [2, 5, 3, 7]), (0, [2, 3, 6, 7]), (1, [2, 5, 4, 6]), (1, [2, 5, 4, 7]), (0, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK59_4 : checkFootprintTags B59 4 tags59_4 = true := by decide +kernel
theorem labelsOK59_4 : checkTagLabels models4 tags59_4 = true := by decide +kernel

def tags59_6 : List (RootTag 8) := [(1187, [0, 1, 2, 5, 4, 3]), (77, [0, 1, 4, 2, 3, 6]), (77, [0, 1, 4, 2, 3, 7]), (77, [0, 2, 5, 1, 3, 6]), (77, [0, 2, 5, 1, 3, 7]), (11, [0, 1, 2, 3, 6, 7]), (86, [1, 2, 0, 5, 4, 6]), (86, [1, 2, 0, 5, 4, 7]), (13, [0, 1, 4, 2, 6, 7]), (13, [0, 2, 5, 1, 6, 7]), (13, [0, 1, 4, 3, 5, 6]), (13, [0, 1, 4, 3, 5, 7]), (13, [0, 1, 4, 3, 6, 7]), (3, [0, 1, 3, 5, 6, 7]), (3, [1, 0, 4, 5, 6, 7]), (13, [0, 2, 5, 3, 4, 6]), (13, [0, 2, 5, 3, 4, 7]), (3, [0, 2, 3, 4, 6, 7]), (13, [0, 2, 5, 3, 6, 7]), (3, [2, 0, 5, 4, 6, 7]), (1, [0, 3, 4, 5, 6, 7]), (12, [1, 2, 5, 4, 3, 6]), (12, [1, 2, 5, 4, 3, 7]), (1, [1, 4, 2, 3, 6, 7]), (1, [2, 5, 1, 3, 6, 7]), (12, [1, 2, 5, 4, 6, 7]), (1, [1, 4, 3, 5, 6, 7]), (1, [2, 5, 3, 4, 6, 7])]
theorem tagsOK59_6 : checkFootprintTags B59 6 tags59_6 = true := by decide +kernel
theorem labelsOK59_6 : checkTagLabels models6 tags59_6 = true := by decide +kernel


theorem score59_0 : Erdos23Certificate89H8.block0 B59 = (42563601283046215680000000000000) := by decide +kernel


theorem score59_1 : fastTagged1 B59 tags59_4 + 0 = (-3608893828438805521122077243520) := by decide +kernel


theorem score59_2 : Erdos23Certificate89H8.independentPairScore B59 + (tg3 B59 tags59_6 + 0) = (0) := by decide +kernel


theorem score59_3 : fastTagged4 B59 tags59_4 + 0 = (1274893369121162392031592032640) := by decide +kernel


theorem score59_4 : taggedBlock4 B59 tags59_6 = (0) := by decide +kernel


theorem score59_5 : Erdos23Certificate89H8.block5 B59 = (-370842020578149120000000000000) := by decide +kernel


theorem score59_6 : taggedBlock6 B59 tags59_6 = (-48351032217973844933855716512000) := by decide +kernel


theorem score59_7 : taggedBlock7 B59 tags59_6 = (0) := by decide +kernel


theorem score59_8 : fastTagged15 B59 tags59_4 + 0 = (0) := by decide +kernel


theorem score59_9 : taggedBlock9 B59 tags59_6 = (-12235292094420077760000000000000) := by decide +kernel


theorem score59_10 : fastTagged21 B59 tags59_4 + 0 = (3928343254075396083037862062080) := by decide +kernel


theorem score59_11 : taggedBlock11 B59 tags59_6 = (-59810455260972662400000000000000) := by decide +kernel


theorem score59_12 : taggedBlock12 B59 tags59_6 = (0) := by decide +kernel


theorem score59_13 : fastTagged29 B59 tags59_3 + 0 = (1859873147990018167338403948800) := by decide +kernel


theorem score59_14 : fastTagged30 B59 tags59_4 + 0 = (25914993867601030314914341777920) := by decide +kernel


theorem score59_15 : fastTagged31 B59 tags59_4 + 0 = (3189745660806257949287088933120) := by decide +kernel


theorem score59_16 : taggedBlock16 B59 tags59_6 = (0) := by decide +kernel


theorem score59_17 : fastTagged37 B59 tags59_3 + 0 = (6888107920249254241136399097600) := by decide +kernel


theorem score59_18 : taggedBlock18 B59 tags59_6 = (-2534145836726972160000000000000) := by decide +kernel


theorem score59_19 : fastTagged43 B59 tags59_4 + 0 = (58400798539469031067882706104320) := by decide +kernel


theorem score59_20 : taggedBlock20 B59 tags59_6 = (-24451977522090666240000000000000) := by decide +kernel


theorem score59_21 : fastTagged48 B59 tags59_3 + 0 = (4197349310258987214444799948800) := by decide +kernel


theorem score59_22 : quadFast49 B59 tags59_2 + 0 = (361479361007952872589088800000) := by decide +kernel


theorem score59_23 : taggedBlock23 B59 tags59_6 = (0) := by decide +kernel


theorem score59_24 : fastTagged51 B59 tags59_2 + 0 = (1002698916510837633463243929600) := by decide +kernel


theorem score59_25 : Erdos23Certificate89H8.block25 B59 = (-7349594235308519040000000000000) := by decide +kernel


theorem score59_26 : taggedBlock26 B59 tags59_6 = (0) := by decide +kernel


theorem score59_27 : Erdos23Certificate89H8.compressedBlock27 B59 = (8993241827623025280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked59 : score (Erdos23Enumeration.matrix 8 0x108b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B59 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B59 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B59 x y = Erdos23Certificate89H8Core.B59 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B59 symmetric Erdos23Certificate89H8Core.tags59_2  Erdos23Certificate89H8Core.tags59_3  Erdos23Certificate89H8Core.tags59_4  Erdos23Certificate89H8Core.tags59_6
    Erdos23Certificate89H8Core.tagsOK59_2 Erdos23Certificate89H8Core.labelsOK59_2 Erdos23Certificate89H8Core.tagsOK59_3 Erdos23Certificate89H8Core.labelsOK59_3 Erdos23Certificate89H8Core.tagsOK59_4 Erdos23Certificate89H8Core.labelsOK59_4 Erdos23Certificate89H8Core.tagsOK59_6 Erdos23Certificate89H8Core.labelsOK59_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score59_0, Erdos23Certificate89H8Core.score59_1, Erdos23Certificate89H8Core.score59_2, Erdos23Certificate89H8Core.score59_3, Erdos23Certificate89H8Core.score59_4, Erdos23Certificate89H8Core.score59_5, Erdos23Certificate89H8Core.score59_6, Erdos23Certificate89H8Core.score59_7, Erdos23Certificate89H8Core.score59_8, Erdos23Certificate89H8Core.score59_9, Erdos23Certificate89H8Core.score59_10, Erdos23Certificate89H8Core.score59_11, Erdos23Certificate89H8Core.score59_12, Erdos23Certificate89H8Core.score59_13, Erdos23Certificate89H8Core.score59_14, Erdos23Certificate89H8Core.score59_15, Erdos23Certificate89H8Core.score59_16, Erdos23Certificate89H8Core.score59_17, Erdos23Certificate89H8Core.score59_18, Erdos23Certificate89H8Core.score59_19, Erdos23Certificate89H8Core.score59_20, Erdos23Certificate89H8Core.score59_21, Erdos23Certificate89H8Core.score59_22, Erdos23Certificate89H8Core.score59_23, Erdos23Certificate89H8Core.score59_24, Erdos23Certificate89H8Core.score59_25, Erdos23Certificate89H8Core.score59_26, Erdos23Certificate89H8Core.score59_27]
  decide +kernel

end Erdos23Certificate89H8

