import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B101 : Matrix 8 := fromRows 8 #[6, 73, 81, 34, 36, 152, 6, 32]

def tags101_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK101_2 : checkFootprintTags B101 2 tags101_2 = true := by decide +kernel
theorem labelsOK101_2 : checkTagLabels models2 tags101_2 = true := by decide +kernel

def tags101_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (1, [5, 7, 1]), (1, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (3, [5, 4, 7]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK101_3 : checkFootprintTags B101 3 tags101_3 = true := by decide +kernel
theorem labelsOK101_3 : checkTagLabels models3 tags101_3 = true := by decide +kernel

def tags101_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (3, [1, 0, 6, 5]), (12, [0, 5, 7, 1]), (3, [1, 0, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (12, [0, 5, 7, 2]), (3, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [3, 5, 0, 6]), (3, [5, 3, 7, 0]), (0, [0, 3, 6, 7]), (1, [4, 5, 0, 6]), (3, [5, 4, 7, 0]), (0, [0, 4, 6, 7]), (1, [5, 7, 0, 6]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (3, [6, 1, 2, 5]), (1, [5, 7, 1, 2]), (3, [6, 1, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (1, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (13, [3, 5, 7, 1]), (3, [1, 3, 6, 7]), (12, [1, 4, 5, 6]), (3, [5, 4, 7, 1]), (1, [1, 6, 4, 7]), (12, [1, 5, 7, 6]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (1, [2, 4, 3, 7]), (12, [2, 3, 5, 6]), (3, [5, 3, 7, 2]), (1, [2, 6, 3, 7]), (13, [2, 4, 5, 6]), (13, [4, 5, 7, 2]), (3, [2, 4, 6, 7]), (12, [2, 5, 7, 6]), (3, [5, 3, 4, 6]), (11, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (3, [5, 3, 7, 6]), (3, [5, 4, 7, 6])]
theorem tagsOK101_4 : checkFootprintTags B101 4 tags101_4 = true := by decide +kernel
theorem labelsOK101_4 : checkTagLabels models4 tags101_4 = true := by decide +kernel

def tags101_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (86, [1, 2, 0, 4, 3, 7]), (3298, [1, 2, 3, 5, 0, 6]), (1196, [0, 5, 3, 1, 7, 2]), (94, [1, 2, 0, 6, 3, 7]), (3298, [2, 1, 4, 5, 0, 6]), (1196, [0, 5, 4, 2, 7, 1]), (94, [2, 1, 0, 6, 4, 7]), (3296, [0, 6, 5, 7, 1, 2]), (1110, [1, 5, 3, 4, 0, 6]), (1110, [5, 1, 3, 0, 4, 7]), (11, [1, 0, 3, 6, 4, 7]), (1110, [1, 5, 3, 7, 0, 6]), (1108, [1, 5, 4, 7, 0, 6]), (1110, [2, 5, 4, 3, 0, 6]), (1110, [5, 2, 4, 0, 3, 7]), (11, [2, 0, 4, 6, 3, 7]), (1108, [2, 5, 3, 7, 0, 6]), (1110, [2, 5, 4, 7, 0, 6]), (11, [5, 3, 4, 7, 0, 6]), (3440, [1, 2, 5, 4, 3, 6]), (1187, [5, 3, 4, 2, 1, 7]), (86, [1, 2, 6, 4, 3, 7]), (1196, [5, 6, 1, 3, 2, 7]), (1196, [5, 6, 2, 4, 1, 7]), (1110, [5, 1, 3, 6, 4, 7]), (1110, [5, 2, 4, 6, 3, 7])]
theorem tagsOK101_6 : checkFootprintTags B101 6 tags101_6 = true := by decide +kernel
theorem labelsOK101_6 : checkTagLabels models6 tags101_6 = true := by decide +kernel


theorem score101_0 : Erdos23Certificate89H8.block0 B101 = (-8924626075477432320000000000000) := by decide +kernel


theorem score101_1 : fastTagged1 B101 tags101_4 + 0 = (7011559640898542230884247898880) := by decide +kernel


theorem score101_2 : Erdos23Certificate89H8.independentPairScore B101 + (tg3 B101 tags101_6 + 0) = (0) := by decide +kernel


theorem score101_3 : fastTagged4 B101 tags101_4 + 0 = (-1362327280133883046215313804800) := by decide +kernel


theorem score101_4 : taggedBlock4 B101 tags101_6 = (10932037033015767211924506048000) := by decide +kernel


theorem score101_5 : Erdos23Certificate89H8.block5 B101 = (361333250819735040000000000000) := by decide +kernel


theorem score101_6 : taggedBlock6 B101 tags101_6 = (0) := by decide +kernel


theorem score101_7 : taggedBlock7 B101 tags101_6 = (7325372009625887403401358528000) := by decide +kernel


theorem score101_8 : fastTagged15 B101 tags101_4 + 0 = (9159305007318434056320276401280) := by decide +kernel


theorem score101_9 : taggedBlock9 B101 tags101_6 = (100781220217265280000000000000) := by decide +kernel


theorem score101_10 : fastTagged21 B101 tags101_4 + 0 = (-9901992429719647360313329405440) := by decide +kernel


theorem score101_11 : taggedBlock11 B101 tags101_6 = (-55223503542628194751485963840000) := by decide +kernel


theorem score101_12 : taggedBlock12 B101 tags101_6 = (4415393331591889432189840128000) := by decide +kernel


theorem score101_13 : memoGram29 B101 tags101_3 + 0 = (-3596423874882429444699508185600) := by decide +kernel


theorem score101_14 : fusedGram30 B101 tags101_4 + 0 = (4339163064848735927101748567040) := by decide +kernel


theorem score101_15 : fastTagged31 B101 tags101_4 + 0 = (1934335666980792847305070521600) := by decide +kernel


theorem score101_16 : taggedBlock16 B101 tags101_6 = (-679935733836226560000000000000) := by decide +kernel


theorem score101_17 : memoGram37 B101 tags101_3 + 0 = (-21705237053275683274721172403200) := by decide +kernel


theorem score101_18 : taggedBlock18 B101 tags101_6 = (42162765550452328320000000000000) := by decide +kernel


theorem score101_19 : fastTagged43 B101 tags101_4 + 0 = (8781928305541557558293419499520) := by decide +kernel


theorem score101_20 : taggedBlock20 B101 tags101_6 = (15739068314011996800000000000000) := by decide +kernel


theorem score101_21 : memoGram48 B101 tags101_3 + 0 = (1081912377756679405910851046400) := by decide +kernel


theorem score101_22 : quadFast49 B101 tags101_2 + 0 = (-4276896971569743467263030560000) := by decide +kernel


theorem score101_23 : taggedBlock23 B101 tags101_6 = (0) := by decide +kernel


theorem score101_24 : memoGram51 B101 tags101_2 + 0 = (-58317468535767174779432217600) := by decide +kernel


theorem score101_25 : Erdos23Certificate89H8.block25 B101 = (-9362111658917947776000000000000) := by decide +kernel


theorem score101_26 : taggedBlock26 B101 tags101_6 = (0) := by decide +kernel


theorem score101_27 : Erdos23Certificate89H8.compressedBlock27 B101 = (1612166912188398720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked101 : score (Erdos23Enumeration.matrix 8 0x4036113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B101 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B101 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B101 x y = Erdos23Certificate89H8Core.B101 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B101 symmetric Erdos23Certificate89H8Core.tags101_2  Erdos23Certificate89H8Core.tags101_3  Erdos23Certificate89H8Core.tags101_4  Erdos23Certificate89H8Core.tags101_6
    Erdos23Certificate89H8Core.tagsOK101_2 Erdos23Certificate89H8Core.labelsOK101_2 Erdos23Certificate89H8Core.tagsOK101_3 Erdos23Certificate89H8Core.labelsOK101_3 Erdos23Certificate89H8Core.tagsOK101_4 Erdos23Certificate89H8Core.labelsOK101_4 Erdos23Certificate89H8Core.tagsOK101_6 Erdos23Certificate89H8Core.labelsOK101_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score101_0, Erdos23Certificate89H8Core.score101_1, Erdos23Certificate89H8Core.score101_2, Erdos23Certificate89H8Core.score101_3, Erdos23Certificate89H8Core.score101_4, Erdos23Certificate89H8Core.score101_5, Erdos23Certificate89H8Core.score101_6, Erdos23Certificate89H8Core.score101_7, Erdos23Certificate89H8Core.score101_8, Erdos23Certificate89H8Core.score101_9, Erdos23Certificate89H8Core.score101_10, Erdos23Certificate89H8Core.score101_11, Erdos23Certificate89H8Core.score101_12, Erdos23Certificate89H8Core.score101_13, Erdos23Certificate89H8Core.score101_14, Erdos23Certificate89H8Core.score101_15, Erdos23Certificate89H8Core.score101_16, Erdos23Certificate89H8Core.score101_17, Erdos23Certificate89H8Core.score101_18, Erdos23Certificate89H8Core.score101_19, Erdos23Certificate89H8Core.score101_20, Erdos23Certificate89H8Core.score101_21, Erdos23Certificate89H8Core.score101_22, Erdos23Certificate89H8Core.score101_23, Erdos23Certificate89H8Core.score101_24, Erdos23Certificate89H8Core.score101_25, Erdos23Certificate89H8Core.score101_26, Erdos23Certificate89H8Core.score101_27]
  decide +kernel

end Erdos23Certificate89H8
