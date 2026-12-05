import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B365 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 70, 137, 144, 96]

def tags365_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK365_2 : checkFootprintTags B365 2 tags365_2 = true := by decide +kernel
theorem labelsOK365_2 : checkTagLabels models2 tags365_2 = true := by decide +kernel

def tags365_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [4, 6, 0]), (0, [0, 4, 7]), (1, [0, 5, 6]), (3, [5, 0, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (1, [6, 7, 2]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (1, [6, 7, 3]), (1, [4, 6, 5]), (1, [5, 7, 4]), (3, [6, 4, 7]), (3, [7, 5, 6])]
theorem tagsOK365_3 : checkFootprintTags B365 3 tags365_3 = true := by decide +kernel
theorem labelsOK365_3 : checkTagLabels models3 tags365_3 = true := by decide +kernel

def tags365_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [1, 4, 6, 0]), (3, [1, 0, 4, 7]), (3, [0, 1, 5, 6]), (13, [0, 5, 7, 1]), (12, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [2, 4, 6, 0]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (12, [0, 6, 7, 2]), (3, [5, 0, 3, 4]), (1, [4, 6, 0, 3]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (11, [5, 0, 3, 7]), (1, [6, 7, 0, 3]), (12, [0, 4, 6, 5]), (3, [5, 0, 7, 4]), (3, [6, 4, 7, 0]), (13, [5, 7, 6, 0]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (1, [6, 7, 1, 2]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [3, 5, 7, 1]), (12, [1, 6, 7, 3]), (3, [4, 1, 6, 5]), (12, [1, 5, 7, 4]), (13, [4, 6, 7, 1]), (3, [7, 5, 6, 1]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (13, [3, 5, 7, 2]), (12, [2, 6, 7, 3]), (3, [4, 2, 6, 5]), (12, [2, 5, 7, 4]), (13, [4, 6, 7, 2]), (3, [7, 5, 6, 2]), (12, [3, 4, 6, 5]), (3, [5, 3, 7, 4]), (3, [6, 4, 7, 3]), (13, [5, 7, 6, 3]), (13, [6, 7, 5, 4])]
theorem tagsOK365_4 : checkFootprintTags B365 4 tags365_4 = true := by decide +kernel
theorem labelsOK365_4 : checkTagLabels models4 tags365_4 = true := by decide +kernel

def tags365_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 4, 6, 0, 3]), (222, [1, 2, 0, 3, 4, 7]), (222, [0, 3, 1, 2, 5, 6]), (3302, [0, 3, 5, 7, 1, 2]), (3296, [0, 3, 6, 7, 1, 2]), (1182, [0, 4, 1, 2, 6, 5]), (3298, [0, 4, 5, 7, 1, 2]), (3298, [4, 0, 6, 7, 1, 2]), (1110, [0, 7, 5, 6, 1, 2]), (3298, [1, 5, 4, 6, 0, 3]), (1182, [1, 5, 0, 3, 7, 4]), (1110, [1, 6, 4, 7, 0, 3]), (3298, [5, 1, 7, 6, 0, 3]), (3440, [0, 4, 7, 6, 5, 1]), (3298, [2, 5, 4, 6, 0, 3]), (1182, [2, 5, 0, 3, 7, 4]), (1110, [2, 6, 4, 7, 0, 3]), (3298, [5, 2, 7, 6, 0, 3]), (3440, [0, 4, 7, 6, 5, 2]), (1110, [5, 6, 7, 4, 0, 3]), (1182, [3, 4, 1, 2, 6, 5]), (3298, [3, 4, 5, 7, 1, 2]), (3298, [4, 3, 6, 7, 1, 2]), (1110, [3, 7, 5, 6, 1, 2]), (1110, [4, 7, 6, 5, 1, 2]), (3440, [1, 5, 6, 7, 4, 3]), (3440, [2, 5, 6, 7, 4, 3])]
theorem tagsOK365_6 : checkFootprintTags B365 6 tags365_6 = true := by decide +kernel
theorem labelsOK365_6 : checkTagLabels models6 tags365_6 = true := by decide +kernel


theorem score365_0 : Erdos23Certificate89H8.block0 B365 = (-34668739754739256320000000000000) := by decide +kernel


theorem score365_1 : fastTagged1 B365 tags365_4 + 0 = (12353869755209480000386756561920) := by decide +kernel


theorem score365_2 : Erdos23Certificate89H8.independentPairScore B365 + (tg3 B365 tags365_6 + 0) = (0) := by decide +kernel


theorem score365_3 : fastTagged4 B365 tags365_4 + 0 = (992553255090660056244361975680) := by decide +kernel


theorem score365_4 : taggedBlock4 B365 tags365_6 = (-4756951597292913465617341248000) := by decide +kernel


theorem score365_5 : Erdos23Certificate89H8.block5 B365 = (-902863558172378880000000000000) := by decide +kernel


theorem score365_6 : taggedBlock6 B365 tags365_6 = (854976403396453138547281920000) := by decide +kernel


theorem score365_7 : taggedBlock7 B365 tags365_6 = (-3438943668458610581350287360000) := by decide +kernel


theorem score365_8 : fastTagged15 B365 tags365_4 + 0 = (-25074331775908218309163381194240) := by decide +kernel


theorem score365_9 : taggedBlock9 B365 tags365_6 = (0) := by decide +kernel


theorem score365_10 : fastTagged21 B365 tags365_4 + 0 = (14746622324454243621477395205120) := by decide +kernel


theorem score365_11 : taggedBlock11 B365 tags365_6 = (52034974266028372642698909696000) := by decide +kernel


theorem score365_12 : taggedBlock12 B365 tags365_6 = (79508517472733247360000000000000) := by decide +kernel


theorem score365_13 : fastTagged29 B365 tags365_3 + 0 = (-3728302689069523646753097888000) := by decide +kernel


theorem score365_14 : fastTagged30 B365 tags365_4 + 0 = (-1445281345083764090471764124160) := by decide +kernel


theorem score365_15 : fastTagged31 B365 tags365_4 + 0 = (-6674822586315505515536192901120) := by decide +kernel


theorem score365_16 : taggedBlock16 B365 tags365_6 = (-1749496243328951040000000000000) := by decide +kernel


theorem score365_17 : fastTagged37 B365 tags365_3 + 0 = (7280263790746931029437160876800) := by decide +kernel


theorem score365_18 : taggedBlock18 B365 tags365_6 = (-10377354788568472320000000000000) := by decide +kernel


theorem score365_19 : fastTagged43 B365 tags365_4 + 0 = (-36391153813675052755863807014400) := by decide +kernel


theorem score365_20 : taggedBlock20 B365 tags365_6 = (0) := by decide +kernel


theorem score365_21 : fastTagged48 B365 tags365_3 + 0 = (-2712318104969677610260019827200) := by decide +kernel


theorem score365_22 : fastTagged49 B365 tags365_2 + 0 = (-11849174725837598148822020352000) := by decide +kernel


theorem score365_23 : taggedBlock23 B365 tags365_6 = (0) := by decide +kernel


theorem score365_24 : fastTagged51 B365 tags365_2 + 0 = (1810075742092044637566056870400) := by decide +kernel


theorem score365_25 : Erdos23Certificate89H8.block25 B365 = (-26360117610500120832000000000000) := by decide +kernel


theorem score365_26 : taggedBlock26 B365 tags365_6 = (0) := by decide +kernel


theorem score365_27 : Erdos23Certificate89H8.compressedBlock27 B365 = (410461894571541120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked365 : score (Erdos23Enumeration.matrix 8 0xc0825b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B365 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B365 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B365 x y = Erdos23Certificate89H8Core.B365 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B365 symmetric Erdos23Certificate89H8Core.tags365_2  Erdos23Certificate89H8Core.tags365_3  Erdos23Certificate89H8Core.tags365_4  Erdos23Certificate89H8Core.tags365_6
    Erdos23Certificate89H8Core.tagsOK365_2 Erdos23Certificate89H8Core.labelsOK365_2 Erdos23Certificate89H8Core.tagsOK365_3 Erdos23Certificate89H8Core.labelsOK365_3 Erdos23Certificate89H8Core.tagsOK365_4 Erdos23Certificate89H8Core.labelsOK365_4 Erdos23Certificate89H8Core.tagsOK365_6 Erdos23Certificate89H8Core.labelsOK365_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score365_0, Erdos23Certificate89H8Core.score365_1, Erdos23Certificate89H8Core.score365_2, Erdos23Certificate89H8Core.score365_3, Erdos23Certificate89H8Core.score365_4, Erdos23Certificate89H8Core.score365_5, Erdos23Certificate89H8Core.score365_6, Erdos23Certificate89H8Core.score365_7, Erdos23Certificate89H8Core.score365_8, Erdos23Certificate89H8Core.score365_9, Erdos23Certificate89H8Core.score365_10, Erdos23Certificate89H8Core.score365_11, Erdos23Certificate89H8Core.score365_12, Erdos23Certificate89H8Core.score365_13, Erdos23Certificate89H8Core.score365_14, Erdos23Certificate89H8Core.score365_15, Erdos23Certificate89H8Core.score365_16, Erdos23Certificate89H8Core.score365_17, Erdos23Certificate89H8Core.score365_18, Erdos23Certificate89H8Core.score365_19, Erdos23Certificate89H8Core.score365_20, Erdos23Certificate89H8Core.score365_21, Erdos23Certificate89H8Core.score365_22, Erdos23Certificate89H8Core.score365_23, Erdos23Certificate89H8Core.score365_24, Erdos23Certificate89H8Core.score365_25, Erdos23Certificate89H8Core.score365_26, Erdos23Certificate89H8Core.score365_27]
  decide +kernel

end Erdos23Certificate89H8
