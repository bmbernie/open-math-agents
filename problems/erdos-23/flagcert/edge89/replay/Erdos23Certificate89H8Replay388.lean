import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B388 : Matrix 8 := fromRows 8 #[102, 25, 25, 38, 38, 25, 129, 64]

def tags388_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK388_2 : checkFootprintTags B388 2 tags388_2 = true := by decide +kernel
theorem labelsOK388_2 : checkTagLabels models2 tags388_2 = true := by decide +kernel

def tags388_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (3, [5, 0, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK388_3 : checkFootprintTags B388 3 tags388_3 = true := by decide +kernel
theorem labelsOK388_3 : checkTagLabels models3 tags388_3 = true := by decide +kernel

def tags388_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (13, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (13, [0, 6, 7, 2]), (11, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (3, [5, 0, 3, 7]), (3, [6, 0, 7, 3]), (13, [0, 5, 4, 6]), (3, [5, 0, 4, 7]), (3, [6, 0, 7, 4]), (13, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (30, [1, 5, 3, 4]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (12, [1, 6, 7, 3]), (3, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (12, [1, 6, 7, 4]), (1, [6, 7, 1, 5]), (30, [2, 5, 3, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (12, [2, 6, 7, 3]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (12, [2, 6, 7, 4]), (1, [6, 7, 2, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (12, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK388_4 : checkFootprintTags B388 4 tags388_4 = true := by decide +kernel
theorem labelsOK388_4 : checkTagLabels models4 tags388_4 = true := by decide +kernel

def tags388_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (222, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (3298, [0, 3, 6, 7, 1, 2]), (1246, [0, 4, 1, 2, 5, 6]), (222, [0, 4, 1, 2, 5, 7]), (3298, [0, 4, 6, 7, 1, 2]), (1101, [0, 6, 7, 1, 2, 5]), (3302, [1, 5, 0, 6, 3, 4]), (222, [1, 5, 0, 3, 4, 7]), (1110, [1, 6, 0, 7, 3, 4]), (3298, [0, 3, 6, 7, 1, 5]), (3298, [0, 4, 6, 7, 1, 5]), (3302, [2, 5, 0, 6, 3, 4]), (222, [2, 5, 0, 3, 4, 7]), (1110, [2, 6, 0, 7, 3, 4]), (3298, [0, 3, 6, 7, 2, 5]), (3298, [0, 4, 6, 7, 2, 5]), (1110, [5, 6, 0, 7, 3, 4]), (222, [3, 4, 1, 2, 5, 6]), (222, [3, 4, 1, 2, 5, 7]), (3296, [1, 2, 6, 7, 3, 4]), (1100, [3, 6, 7, 1, 2, 5]), (1100, [4, 6, 7, 1, 2, 5]), (3296, [1, 5, 6, 7, 3, 4]), (3296, [2, 5, 6, 7, 3, 4])]
theorem tagsOK388_6 : checkFootprintTags B388 6 tags388_6 = true := by decide +kernel
theorem labelsOK388_6 : checkTagLabels models6 tags388_6 = true := by decide +kernel


theorem score388_0 : Erdos23Certificate89H8.block0 B388 = (-34668739754739256320000000000000) := by decide +kernel


theorem score388_1 : fastTagged1 B388 tags388_4 + 0 = (5797149727409522416545274540800) := by decide +kernel


theorem score388_2 : Erdos23Certificate89H8.independentPairScore B388 + (tg3 B388 tags388_6 + 0) = (0) := by decide +kernel


theorem score388_3 : fastTagged4 B388 tags388_4 + 0 = (1978277208240595577516858543040) := by decide +kernel


theorem score388_4 : taggedBlock4 B388 tags388_6 = (29792832879832481210249770272000) := by decide +kernel


theorem score388_5 : Erdos23Certificate89H8.block5 B388 = (-698835881133815040000000000000) := by decide +kernel


theorem score388_6 : taggedBlock6 B388 tags388_6 = (-44218971190364337866778225408000) := by decide +kernel


theorem score388_7 : taggedBlock7 B388 tags388_6 = (0) := by decide +kernel


theorem score388_8 : fastTagged15 B388 tags388_4 + 0 = (-16262433427716091203028791356160) := by decide +kernel


theorem score388_9 : taggedBlock9 B388 tags388_6 = (0) := by decide +kernel


theorem score388_10 : fastTagged21 B388 tags388_4 + 0 = (18298787504380536272606845585920) := by decide +kernel


theorem score388_11 : taggedBlock11 B388 tags388_6 = (32866121010071493314408988288000) := by decide +kernel


theorem score388_12 : taggedBlock12 B388 tags388_6 = (-27978850660817992320000000000000) := by decide +kernel


theorem score388_13 : fastTagged29 B388 tags388_3 + 0 = (3805453649442503727042653664000) := by decide +kernel


theorem score388_14 : fastTagged30 B388 tags388_4 + 0 = (-4211533289337462410485855507200) := by decide +kernel


theorem score388_15 : fastTagged31 B388 tags388_4 + 0 = (11447528676164877407709739680000) := by decide +kernel


theorem score388_16 : taggedBlock16 B388 tags388_6 = (-12044570895251851413096984960000) := by decide +kernel


theorem score388_17 : fastTagged37 B388 tags388_3 + 0 = (-3634356107837797901577239760000) := by decide +kernel


theorem score388_18 : taggedBlock18 B388 tags388_6 = (-32715095031853617384989463168000) := by decide +kernel


theorem score388_19 : fastTagged43 B388 tags388_4 + 0 = (369251097458467251774793052160) := by decide +kernel


theorem score388_20 : taggedBlock20 B388 tags388_6 = (-1101315104797057920000000000000) := by decide +kernel


theorem score388_21 : fastTagged48 B388 tags388_3 + 0 = (-4310787707654794891753915209600) := by decide +kernel


theorem score388_22 : fastTagged49 B388 tags388_2 + 0 = (-5632736972981172249442351104000) := by decide +kernel


theorem score388_23 : taggedBlock23 B388 tags388_6 = (0) := by decide +kernel


theorem score388_24 : fastTagged51 B388 tags388_2 + 0 = (2190273763401250886231983756800) := by decide +kernel


theorem score388_25 : Erdos23Certificate89H8.block25 B388 = (-37231564510626482304000000000000) := by decide +kernel


theorem score388_26 : taggedBlock26 B388 tags388_6 = (0) := by decide +kernel


theorem score388_27 : Erdos23Certificate89H8.compressedBlock27 B388 = (205230947285770560000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked388 : score (Erdos23Enumeration.matrix 8 0x800e5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B388 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B388 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B388 x y = Erdos23Certificate89H8Core.B388 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B388 symmetric Erdos23Certificate89H8Core.tags388_2  Erdos23Certificate89H8Core.tags388_3  Erdos23Certificate89H8Core.tags388_4  Erdos23Certificate89H8Core.tags388_6
    Erdos23Certificate89H8Core.tagsOK388_2 Erdos23Certificate89H8Core.labelsOK388_2 Erdos23Certificate89H8Core.tagsOK388_3 Erdos23Certificate89H8Core.labelsOK388_3 Erdos23Certificate89H8Core.tagsOK388_4 Erdos23Certificate89H8Core.labelsOK388_4 Erdos23Certificate89H8Core.tagsOK388_6 Erdos23Certificate89H8Core.labelsOK388_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score388_0, Erdos23Certificate89H8Core.score388_1, Erdos23Certificate89H8Core.score388_2, Erdos23Certificate89H8Core.score388_3, Erdos23Certificate89H8Core.score388_4, Erdos23Certificate89H8Core.score388_5, Erdos23Certificate89H8Core.score388_6, Erdos23Certificate89H8Core.score388_7, Erdos23Certificate89H8Core.score388_8, Erdos23Certificate89H8Core.score388_9, Erdos23Certificate89H8Core.score388_10, Erdos23Certificate89H8Core.score388_11, Erdos23Certificate89H8Core.score388_12, Erdos23Certificate89H8Core.score388_13, Erdos23Certificate89H8Core.score388_14, Erdos23Certificate89H8Core.score388_15, Erdos23Certificate89H8Core.score388_16, Erdos23Certificate89H8Core.score388_17, Erdos23Certificate89H8Core.score388_18, Erdos23Certificate89H8Core.score388_19, Erdos23Certificate89H8Core.score388_20, Erdos23Certificate89H8Core.score388_21, Erdos23Certificate89H8Core.score388_22, Erdos23Certificate89H8Core.score388_23, Erdos23Certificate89H8Core.score388_24, Erdos23Certificate89H8Core.score388_25, Erdos23Certificate89H8Core.score388_26, Erdos23Certificate89H8Core.score388_27]
  decide +kernel

end Erdos23Certificate89H8
