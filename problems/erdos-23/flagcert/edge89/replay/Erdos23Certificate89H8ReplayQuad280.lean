import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B280 : Matrix 8 := fromRows 8 #[150, 105, 73, 134, 33, 18, 6, 9]

def tags280_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK280_2 : checkFootprintTags B280 2 tags280_2 = true := by decide +kernel
theorem labelsOK280_2 : checkTagLabels models2 tags280_2 = true := by decide +kernel

def tags280_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (3, [7, 0, 3]), (3, [4, 0, 5]), (1, [0, 4, 6]), (3, [0, 4, 7]), (0, [0, 5, 6]), (1, [0, 7, 5]), (1, [0, 7, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (3, [6, 1, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (3, [5, 1, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (1, [4, 5, 2]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK280_3 : checkFootprintTags B280 3 tags280_3 = true := by decide +kernel
theorem labelsOK280_3 : checkTagLabels models3 tags280_3 = true := by decide +kernel

def tags280_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (30, [0, 3, 1, 7]), (30, [0, 5, 1, 4]), (13, [0, 1, 6, 4]), (11, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (13, [0, 1, 5, 7]), (13, [0, 1, 6, 7]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (30, [0, 3, 2, 7]), (13, [0, 4, 5, 2]), (13, [0, 2, 6, 4]), (11, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (3, [0, 2, 7, 5]), (13, [0, 2, 6, 7]), (3, [4, 0, 5, 3]), (1, [0, 4, 3, 6]), (13, [0, 7, 3, 4]), (0, [0, 3, 5, 6]), (3, [7, 0, 3, 5]), (3, [7, 0, 3, 6]), (3, [4, 0, 5, 6]), (13, [0, 4, 5, 7]), (3, [0, 4, 7, 6]), (1, [0, 7, 5, 6]), (3, [3, 1, 2, 4]), (13, [1, 3, 2, 5]), (30, [1, 2, 3, 6]), (11, [3, 1, 2, 7]), (3, [5, 1, 4, 2]), (3, [6, 1, 2, 4]), (0, [1, 2, 4, 7]), (13, [1, 6, 2, 5]), (1, [1, 5, 2, 7]), (3, [6, 1, 2, 7]), (13, [1, 5, 4, 3]), (3, [1, 3, 6, 4]), (3, [3, 1, 7, 4]), (11, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (13, [1, 3, 7, 6]), (13, [1, 5, 4, 6]), (3, [5, 1, 4, 7]), (1, [1, 6, 4, 7]), (3, [1, 5, 6, 7]), (12, [2, 4, 5, 3]), (3, [2, 3, 6, 4]), (3, [3, 2, 7, 4]), (3, [2, 3, 6, 5]), (3, [3, 2, 7, 5]), (13, [2, 3, 7, 6]), (12, [2, 4, 5, 6]), (1, [4, 5, 2, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (1, [4, 5, 3, 6]), (12, [3, 4, 5, 7]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (1, [4, 5, 6, 7])]
theorem tagsOK280_4 : checkFootprintTags B280 4 tags280_4 = true := by decide +kernel
theorem labelsOK280_4 : checkTagLabels models4 tags280_4 = true := by decide +kernel

def tags280_6 : List (RootTag 8) := [(3448, [0, 3, 5, 1, 4, 2]), (3302, [1, 2, 0, 4, 3, 6]), (1246, [0, 3, 1, 2, 7, 4]), (1246, [1, 2, 0, 3, 6, 5]), (3302, [0, 3, 1, 5, 2, 7]), (3576, [0, 3, 6, 1, 2, 7]), (3448, [0, 5, 6, 1, 2, 4]), (1118, [0, 5, 1, 4, 2, 7]), (1118, [0, 6, 1, 2, 4, 7]), (1197, [0, 1, 6, 2, 5, 7]), (1118, [1, 4, 0, 5, 3, 6]), (3448, [0, 3, 5, 1, 4, 7]), (1197, [0, 1, 3, 7, 6, 4]), (1118, [1, 7, 0, 3, 5, 6]), (1197, [0, 1, 5, 4, 6, 7]), (1110, [2, 4, 0, 5, 3, 6]), (3298, [0, 3, 4, 5, 2, 7]), (1197, [0, 2, 3, 7, 6, 4]), (94, [2, 7, 0, 3, 6, 5]), (1187, [0, 2, 4, 5, 6, 7]), (86, [4, 7, 0, 3, 5, 6]), (3298, [1, 2, 5, 4, 3, 6]), (1110, [3, 5, 1, 4, 2, 7]), (94, [3, 6, 1, 2, 7, 4]), (1197, [1, 3, 2, 6, 7, 5]), (86, [5, 6, 1, 2, 4, 7]), (1187, [1, 3, 5, 4, 7, 6]), (1185, [2, 3, 4, 5, 7, 6])]
theorem tagsOK280_6 : checkFootprintTags B280 6 tags280_6 = true := by decide +kernel
theorem labelsOK280_6 : checkTagLabels models6 tags280_6 = true := by decide +kernel


theorem score280_0 : Erdos23Certificate89H8.block0 B280 = (-34668739754739256320000000000000) := by decide +kernel


theorem score280_1 : fastTagged1 B280 tags280_4 + 0 = (-1739625077647189976199492856320) := by decide +kernel


theorem score280_2 : Erdos23Certificate89H8.independentPairScore B280 + (tg3 B280 tags280_6 + 0) = (0) := by decide +kernel


theorem score280_3 : fastTagged4 B280 tags280_4 + 0 = (181753399577404546620667276800) := by decide +kernel


theorem score280_4 : taggedBlock4 B280 tags280_6 = (-1597453297343095203695952576000) := by decide +kernel


theorem score280_5 : Erdos23Certificate89H8.block5 B280 = (-1016968795273347840000000000000) := by decide +kernel


theorem score280_6 : taggedBlock6 B280 tags280_6 = (41484369031901835746558810112000) := by decide +kernel


theorem score280_7 : taggedBlock7 B280 tags280_6 = (0) := by decide +kernel


theorem score280_8 : fastTagged15 B280 tags280_4 + 0 = (-30471438083215713780328949456640) := by decide +kernel


theorem score280_9 : taggedBlock9 B280 tags280_6 = (49085531459290307520000000000000) := by decide +kernel


theorem score280_10 : fastTagged21 B280 tags280_4 + 0 = (-5371608735436156436990927381760) := by decide +kernel


theorem score280_11 : taggedBlock11 B280 tags280_6 = (33910315441300463673569491584000) := by decide +kernel


theorem score280_12 : taggedBlock12 B280 tags280_6 = (-12430720791399335040000000000000) := by decide +kernel


theorem score280_13 : fastTagged29 B280 tags280_3 + 0 = (388027327556393421755323449600) := by decide +kernel


theorem score280_14 : fastTagged30 B280 tags280_4 + 0 = (-1778991193574066998097570718720) := by decide +kernel


theorem score280_15 : fastTagged31 B280 tags280_4 + 0 = (-12418206273351676479892322407680) := by decide +kernel


theorem score280_16 : taggedBlock16 B280 tags280_6 = (5244401537892967766693243328000) := by decide +kernel


theorem score280_17 : fastTagged37 B280 tags280_3 + 0 = (-19508283463424531190121777593600) := by decide +kernel


theorem score280_18 : taggedBlock18 B280 tags280_6 = (6624237495311472960000000000000) := by decide +kernel


theorem score280_19 : fastTagged43 B280 tags280_4 + 0 = (-3009470430634675277389639027200) := by decide +kernel


theorem score280_20 : taggedBlock20 B280 tags280_6 = (-3946902499166901120000000000000) := by decide +kernel


theorem score280_21 : fastTagged48 B280 tags280_3 + 0 = (4873227109176263431660760601600) := by decide +kernel


theorem score280_22 : quadFast49 B280 tags280_2 + 0 = (-156113911565924167089799488000) := by decide +kernel


theorem score280_23 : taggedBlock23 B280 tags280_6 = (-1749613635548190720000000000000) := by decide +kernel


theorem score280_24 : fastTagged51 B280 tags280_2 + 0 = (-2821368578286032225674126041600) := by decide +kernel


theorem score280_25 : Erdos23Certificate89H8.block25 B280 = (-10045815682991768064000000000000) := by decide +kernel


theorem score280_26 : taggedBlock26 B280 tags280_6 = (0) := by decide +kernel


theorem score280_27 : Erdos23Certificate89H8.compressedBlock27 B280 = (820923789143082240000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked280 : score (Erdos23Enumeration.matrix 8 0x1234873) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B280 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B280 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B280 x y = Erdos23Certificate89H8Core.B280 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B280 symmetric Erdos23Certificate89H8Core.tags280_2  Erdos23Certificate89H8Core.tags280_3  Erdos23Certificate89H8Core.tags280_4  Erdos23Certificate89H8Core.tags280_6
    Erdos23Certificate89H8Core.tagsOK280_2 Erdos23Certificate89H8Core.labelsOK280_2 Erdos23Certificate89H8Core.tagsOK280_3 Erdos23Certificate89H8Core.labelsOK280_3 Erdos23Certificate89H8Core.tagsOK280_4 Erdos23Certificate89H8Core.labelsOK280_4 Erdos23Certificate89H8Core.tagsOK280_6 Erdos23Certificate89H8Core.labelsOK280_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score280_0, Erdos23Certificate89H8Core.score280_1, Erdos23Certificate89H8Core.score280_2, Erdos23Certificate89H8Core.score280_3, Erdos23Certificate89H8Core.score280_4, Erdos23Certificate89H8Core.score280_5, Erdos23Certificate89H8Core.score280_6, Erdos23Certificate89H8Core.score280_7, Erdos23Certificate89H8Core.score280_8, Erdos23Certificate89H8Core.score280_9, Erdos23Certificate89H8Core.score280_10, Erdos23Certificate89H8Core.score280_11, Erdos23Certificate89H8Core.score280_12, Erdos23Certificate89H8Core.score280_13, Erdos23Certificate89H8Core.score280_14, Erdos23Certificate89H8Core.score280_15, Erdos23Certificate89H8Core.score280_16, Erdos23Certificate89H8Core.score280_17, Erdos23Certificate89H8Core.score280_18, Erdos23Certificate89H8Core.score280_19, Erdos23Certificate89H8Core.score280_20, Erdos23Certificate89H8Core.score280_21, Erdos23Certificate89H8Core.score280_22, Erdos23Certificate89H8Core.score280_23, Erdos23Certificate89H8Core.score280_24, Erdos23Certificate89H8Core.score280_25, Erdos23Certificate89H8Core.score280_26, Erdos23Certificate89H8Core.score280_27]
  decide +kernel

end Erdos23Certificate89H8

