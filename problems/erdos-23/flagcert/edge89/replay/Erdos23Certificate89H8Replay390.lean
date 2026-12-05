import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B390 : Matrix 8 := fromRows 8 #[102, 25, 25, 166, 38, 25, 129, 72]

def tags390_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK390_2 : checkFootprintTags B390 2 tags390_2 = true := by decide +kernel
theorem labelsOK390_2 : checkTagLabels models2 tags390_2 = true := by decide +kernel

def tags390_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [3, 7, 0]), (3, [5, 0, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (3, [3, 2, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 7, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (3, [7, 3, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK390_3 : checkFootprintTags B390 3 tags390_3 = true := by decide +kernel
theorem labelsOK390_3 : checkTagLabels models3 tags390_3 = true := by decide +kernel

def tags390_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (13, [1, 3, 7, 0]), (30, [0, 4, 1, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (13, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (13, [2, 3, 7, 0]), (30, [0, 4, 2, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (13, [0, 6, 7, 2]), (11, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (1, [3, 7, 0, 4]), (13, [0, 5, 3, 6]), (13, [3, 5, 0, 7]), (13, [6, 7, 3, 0]), (13, [0, 5, 4, 6]), (3, [5, 0, 4, 7]), (3, [6, 0, 7, 4]), (13, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (11, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (30, [1, 5, 3, 4]), (3, [1, 3, 4, 6]), (13, [1, 3, 7, 4]), (3, [3, 1, 5, 6]), (11, [3, 1, 5, 7]), (13, [3, 7, 6, 1]), (3, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (12, [1, 6, 7, 4]), (1, [6, 7, 1, 5]), (30, [2, 5, 3, 4]), (3, [2, 3, 4, 6]), (13, [2, 3, 7, 4]), (3, [3, 2, 5, 6]), (11, [3, 2, 5, 7]), (13, [3, 7, 6, 2]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (12, [2, 6, 7, 4]), (1, [6, 7, 2, 5]), (3, [5, 3, 4, 6]), (13, [3, 5, 4, 7]), (3, [7, 3, 6, 4]), (13, [3, 7, 6, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK390_4 : checkFootprintTags B390 4 tags390_4 = true := by decide +kernel
theorem labelsOK390_4 : checkTagLabels models4 tags390_4 = true := by decide +kernel

def tags390_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (3302, [1, 2, 3, 7, 0, 4]), (1246, [0, 3, 1, 2, 5, 6]), (1246, [3, 0, 1, 2, 5, 7]), (3308, [0, 3, 7, 6, 1, 2]), (1246, [0, 4, 1, 2, 5, 6]), (222, [0, 4, 1, 2, 5, 7]), (3298, [0, 4, 6, 7, 1, 2]), (1101, [0, 6, 7, 1, 2, 5]), (3302, [1, 5, 0, 6, 3, 4]), (3302, [1, 5, 3, 7, 0, 4]), (1260, [1, 6, 7, 3, 0, 4]), (3308, [0, 3, 7, 6, 1, 5]), (3298, [0, 4, 6, 7, 1, 5]), (3302, [2, 5, 0, 6, 3, 4]), (3302, [2, 5, 3, 7, 0, 4]), (1260, [2, 6, 7, 3, 0, 4]), (3308, [0, 3, 7, 6, 2, 5]), (3298, [0, 4, 6, 7, 2, 5]), (1260, [5, 6, 7, 3, 0, 4]), (222, [3, 4, 1, 2, 5, 6]), (1246, [3, 4, 1, 2, 5, 7]), (3298, [3, 4, 7, 6, 1, 2]), (1101, [3, 7, 6, 1, 2, 5]), (1100, [4, 6, 7, 1, 2, 5]), (3298, [3, 4, 7, 6, 1, 5]), (3298, [3, 4, 7, 6, 2, 5])]
theorem tagsOK390_6 : checkFootprintTags B390 6 tags390_6 = true := by decide +kernel
theorem labelsOK390_6 : checkTagLabels models6 tags390_6 = true := by decide +kernel


theorem score390_0 : Erdos23Certificate89H8.block0 B390 = (-47540796594370168320000000000000) := by decide +kernel


theorem score390_1 : fastTagged1 B390 tags390_4 + 0 = (-21984829715882255246123459754240) := by decide +kernel


theorem score390_2 : Erdos23Certificate89H8.independentPairScore B390 + (tg3 B390 tags390_6 + 0) = (0) := by decide +kernel


theorem score390_3 : fastTagged4 B390 tags390_4 + 0 = (1047293063934497556968846799360) := by decide +kernel


theorem score390_4 : taggedBlock4 B390 tags390_6 = (0) := by decide +kernel


theorem score390_5 : Erdos23Certificate89H8.block5 B390 = (3051023778039283200000000000000) := by decide +kernel


theorem score390_6 : taggedBlock6 B390 tags390_6 = (117223985271896310720476374272000) := by decide +kernel


theorem score390_7 : taggedBlock7 B390 tags390_6 = (0) := by decide +kernel


theorem score390_8 : fastTagged15 B390 tags390_4 + 0 = (16689242314190591909298860814720) := by decide +kernel


theorem score390_9 : taggedBlock9 B390 tags390_6 = (0) := by decide +kernel


theorem score390_10 : fastTagged21 B390 tags390_4 + 0 = (-32866281861030623603137439370240) := by decide +kernel


theorem score390_11 : taggedBlock11 B390 tags390_6 = (40745490675850170100848633984000) := by decide +kernel


theorem score390_12 : taggedBlock12 B390 tags390_6 = (-46696863930256108800000000000000) := by decide +kernel


theorem score390_13 : fastTagged29 B390 tags390_3 + 0 = (1422320492891876394422319436800) := by decide +kernel


theorem score390_14 : fastTagged30 B390 tags390_4 + 0 = (-1025043595351361313856561762560) := by decide +kernel


theorem score390_15 : fastTagged31 B390 tags390_4 + 0 = (20846017893367079819420425044480) := by decide +kernel


theorem score390_16 : taggedBlock16 B390 tags390_6 = (-3071088338816797468908963840000) := by decide +kernel


theorem score390_17 : fastTagged37 B390 tags390_3 + 0 = (12404502098031682716424573564800) := by decide +kernel


theorem score390_18 : taggedBlock18 B390 tags390_6 = (-11062032708145539349599600384000) := by decide +kernel


theorem score390_19 : fastTagged43 B390 tags390_4 + 0 = (761594351853083236681647928320) := by decide +kernel


theorem score390_20 : taggedBlock20 B390 tags390_6 = (-1468811447126876160000000000000) := by decide +kernel


theorem score390_21 : fastTagged48 B390 tags390_3 + 0 = (-3474250105549816364582330150400) := by decide +kernel


theorem score390_22 : fastTagged49 B390 tags390_2 + 0 = (-1072551291133892749422566400000) := by decide +kernel


theorem score390_23 : taggedBlock23 B390 tags390_6 = (0) := by decide +kernel


theorem score390_24 : fastTagged51 B390 tags390_2 + 0 = (433077135897902352248309702400) := by decide +kernel


theorem score390_25 : Erdos23Certificate89H8.block25 B390 = (-25690582827288529920000000000000) := by decide +kernel


theorem score390_26 : taggedBlock26 B390 tags390_6 = (0) := by decide +kernel


theorem score390_27 : Erdos23Certificate89H8.compressedBlock27 B390 = (-18782637686129560320000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked390 : score (Erdos23Enumeration.matrix 8 0x900e5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B390 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B390 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B390 x y = Erdos23Certificate89H8Core.B390 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B390 symmetric Erdos23Certificate89H8Core.tags390_2  Erdos23Certificate89H8Core.tags390_3  Erdos23Certificate89H8Core.tags390_4  Erdos23Certificate89H8Core.tags390_6
    Erdos23Certificate89H8Core.tagsOK390_2 Erdos23Certificate89H8Core.labelsOK390_2 Erdos23Certificate89H8Core.tagsOK390_3 Erdos23Certificate89H8Core.labelsOK390_3 Erdos23Certificate89H8Core.tagsOK390_4 Erdos23Certificate89H8Core.labelsOK390_4 Erdos23Certificate89H8Core.tagsOK390_6 Erdos23Certificate89H8Core.labelsOK390_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score390_0, Erdos23Certificate89H8Core.score390_1, Erdos23Certificate89H8Core.score390_2, Erdos23Certificate89H8Core.score390_3, Erdos23Certificate89H8Core.score390_4, Erdos23Certificate89H8Core.score390_5, Erdos23Certificate89H8Core.score390_6, Erdos23Certificate89H8Core.score390_7, Erdos23Certificate89H8Core.score390_8, Erdos23Certificate89H8Core.score390_9, Erdos23Certificate89H8Core.score390_10, Erdos23Certificate89H8Core.score390_11, Erdos23Certificate89H8Core.score390_12, Erdos23Certificate89H8Core.score390_13, Erdos23Certificate89H8Core.score390_14, Erdos23Certificate89H8Core.score390_15, Erdos23Certificate89H8Core.score390_16, Erdos23Certificate89H8Core.score390_17, Erdos23Certificate89H8Core.score390_18, Erdos23Certificate89H8Core.score390_19, Erdos23Certificate89H8Core.score390_20, Erdos23Certificate89H8Core.score390_21, Erdos23Certificate89H8Core.score390_22, Erdos23Certificate89H8Core.score390_23, Erdos23Certificate89H8Core.score390_24, Erdos23Certificate89H8Core.score390_25, Erdos23Certificate89H8Core.score390_26, Erdos23Certificate89H8Core.score390_27]
  decide +kernel

end Erdos23Certificate89H8
