import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B168 : Matrix 8 := fromRows 8 #[6, 41, 49, 210, 12, 6, 8, 8]

def tags168_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK168_2 : checkFootprintTags B168 2 tags168_2 = true := by decide +kernel
theorem labelsOK168_2 : checkTagLabels models2 tags168_2 = true := by decide +kernel

def tags168_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [3, 6, 0]), (1, [3, 7, 0]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (3, [3, 1, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [3, 6, 2]), (1, [3, 7, 2]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (3, [3, 4, 7]), (1, [3, 6, 5]), (1, [3, 7, 5]), (3, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK168_3 : checkFootprintTags B168 3 tags168_3 = true := by decide +kernel
theorem labelsOK168_3 : checkTagLabels models3 tags168_3 = true := by decide +kernel

def tags168_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [1, 3, 6, 0]), (13, [1, 3, 7, 0]), (3, [1, 0, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (12, [0, 3, 6, 2]), (12, [0, 3, 7, 2]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (1, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (3, [3, 4, 6, 0]), (3, [3, 4, 7, 0]), (1, [3, 6, 0, 5]), (1, [3, 7, 0, 5]), (3, [3, 6, 7, 0]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (3, [3, 1, 6, 2]), (3, [3, 1, 7, 2]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (11, [3, 1, 4, 7]), (13, [1, 3, 6, 5]), (13, [1, 3, 7, 5]), (11, [3, 1, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (13, [3, 4, 2, 6]), (13, [3, 4, 2, 7]), (12, [2, 3, 6, 5]), (12, [2, 3, 7, 5]), (3, [3, 6, 7, 2]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (3, [3, 4, 6, 5]), (3, [3, 4, 7, 5]), (11, [3, 4, 6, 7]), (3, [3, 6, 7, 5]), (0, [4, 5, 6, 7])]
theorem tagsOK168_4 : checkFootprintTags B168 4 tags168_4 = true := by decide +kernel
theorem labelsOK168_4 : checkTagLabels models4 tags168_4 = true := by decide +kernel

def tags168_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [3, 0, 2, 4, 1, 6]), (1260, [3, 0, 2, 4, 1, 7]), (3298, [1, 2, 3, 6, 0, 5]), (3298, [1, 2, 3, 7, 0, 5]), (1110, [3, 0, 1, 2, 6, 7]), (94, [2, 1, 0, 5, 4, 6]), (94, [2, 1, 0, 5, 4, 7]), (13, [0, 2, 4, 1, 6, 7]), (30, [0, 5, 1, 2, 6, 7]), (1109, [1, 3, 4, 6, 0, 5]), (1109, [1, 3, 4, 7, 0, 5]), (1101, [3, 1, 0, 4, 6, 7]), (1109, [1, 3, 6, 7, 0, 5]), (3, [1, 0, 5, 4, 6, 7]), (1110, [2, 3, 4, 6, 0, 5]), (1110, [2, 3, 4, 7, 0, 5]), (1110, [3, 2, 4, 0, 6, 7]), (1108, [2, 3, 6, 7, 0, 5]), (11, [2, 0, 4, 5, 6, 7]), (11, [3, 4, 6, 7, 0, 5]), (1260, [3, 2, 5, 1, 4, 6]), (1260, [3, 2, 5, 1, 4, 7]), (1101, [3, 4, 2, 1, 6, 7]), (1110, [3, 5, 1, 2, 6, 7]), (13, [2, 5, 1, 4, 6, 7]), (1101, [3, 1, 5, 4, 6, 7]), (1110, [3, 2, 4, 5, 6, 7])]
theorem tagsOK168_6 : checkFootprintTags B168 6 tags168_6 = true := by decide +kernel
theorem labelsOK168_6 : checkTagLabels models6 tags168_6 = true := by decide +kernel


theorem score168_0 : Erdos23Certificate89H8.block0 B168 = (-8924626075477432320000000000000) := by decide +kernel


theorem score168_1 : fastTagged1 B168 tags168_4 + 0 = (-2166324962117263493424562252800) := by decide +kernel


theorem score168_2 : Erdos23Certificate89H8.independentPairScore B168 + (tg3 B168 tags168_6 + 0) = (0) := by decide +kernel


theorem score168_3 : fastTagged4 B168 tags168_4 + 0 = (567298401239027593892589349440) := by decide +kernel


theorem score168_4 : taggedBlock4 B168 tags168_6 = (0) := by decide +kernel


theorem score168_5 : Erdos23Certificate89H8.block5 B168 = (-641841958692950400000000000000) := by decide +kernel


theorem score168_6 : taggedBlock6 B168 tags168_6 = (-11752633985016133440000000000000) := by decide +kernel


theorem score168_7 : taggedBlock7 B168 tags168_6 = (0) := by decide +kernel


theorem score168_8 : fastTagged15 B168 tags168_4 + 0 = (12547438789529587555617389112960) := by decide +kernel


theorem score168_9 : taggedBlock9 B168 tags168_6 = (-1169343895846452480000000000000) := by decide +kernel


theorem score168_10 : fastTagged21 B168 tags168_4 + 0 = (9053178676989943802812732638720) := by decide +kernel


theorem score168_11 : taggedBlock11 B168 tags168_6 = (-41044705717462701662973283488000) := by decide +kernel


theorem score168_12 : taggedBlock12 B168 tags168_6 = (0) := by decide +kernel


theorem score168_13 : memoGram29 B168 tags168_3 + 0 = (8523365233796420431401049564800) := by decide +kernel


theorem score168_14 : fastTagged30 B168 tags168_4 + 0 = (2116769570977675635782328395520) := by decide +kernel


theorem score168_15 : fastTagged31 B168 tags168_4 + 0 = (2979701043743815205242408189440) := by decide +kernel


theorem score168_16 : taggedBlock16 B168 tags168_6 = (4215143720129569920000000000000) := by decide +kernel


theorem score168_17 : memoGram37 B168 tags168_3 + 0 = (-9712565093335554896472570297600) := by decide +kernel


theorem score168_18 : taggedBlock18 B168 tags168_6 = (-10581734642264755200000000000000) := by decide +kernel


theorem score168_19 : fastTagged43 B168 tags168_4 + 0 = (8022033587271058200390534232320) := by decide +kernel


theorem score168_20 : taggedBlock20 B168 tags168_6 = (37367117306182540800000000000000) := by decide +kernel


theorem score168_21 : memoGram48 B168 tags168_3 + 0 = (-1956177202484880491303794252800) := by decide +kernel


theorem score168_22 : quadFast49 B168 tags168_2 + 0 = (396760477167682039206793152000) := by decide +kernel


theorem score168_23 : taggedBlock23 B168 tags168_6 = (0) := by decide +kernel


theorem score168_24 : memoGram51 B168 tags168_2 + 0 = (-110774631044960240452018848000) := by decide +kernel


theorem score168_25 : Erdos23Certificate89H8.block25 B168 = (-2868369311050290432000000000000) := by decide +kernel


theorem score168_26 : taggedBlock26 B168 tags168_6 = (0) := by decide +kernel


theorem score168_27 : Erdos23Certificate89H8.compressedBlock27 B168 = (5025991343787912960000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked168 : score (Erdos23Enumeration.matrix 8 0x1041b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B168 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B168 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B168 x y = Erdos23Certificate89H8Core.B168 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B168 symmetric Erdos23Certificate89H8Core.tags168_2  Erdos23Certificate89H8Core.tags168_3  Erdos23Certificate89H8Core.tags168_4  Erdos23Certificate89H8Core.tags168_6
    Erdos23Certificate89H8Core.tagsOK168_2 Erdos23Certificate89H8Core.labelsOK168_2 Erdos23Certificate89H8Core.tagsOK168_3 Erdos23Certificate89H8Core.labelsOK168_3 Erdos23Certificate89H8Core.tagsOK168_4 Erdos23Certificate89H8Core.labelsOK168_4 Erdos23Certificate89H8Core.tagsOK168_6 Erdos23Certificate89H8Core.labelsOK168_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score168_0, Erdos23Certificate89H8Core.score168_1, Erdos23Certificate89H8Core.score168_2, Erdos23Certificate89H8Core.score168_3, Erdos23Certificate89H8Core.score168_4, Erdos23Certificate89H8Core.score168_5, Erdos23Certificate89H8Core.score168_6, Erdos23Certificate89H8Core.score168_7, Erdos23Certificate89H8Core.score168_8, Erdos23Certificate89H8Core.score168_9, Erdos23Certificate89H8Core.score168_10, Erdos23Certificate89H8Core.score168_11, Erdos23Certificate89H8Core.score168_12, Erdos23Certificate89H8Core.score168_13, Erdos23Certificate89H8Core.score168_14, Erdos23Certificate89H8Core.score168_15, Erdos23Certificate89H8Core.score168_16, Erdos23Certificate89H8Core.score168_17, Erdos23Certificate89H8Core.score168_18, Erdos23Certificate89H8Core.score168_19, Erdos23Certificate89H8Core.score168_20, Erdos23Certificate89H8Core.score168_21, Erdos23Certificate89H8Core.score168_22, Erdos23Certificate89H8Core.score168_23, Erdos23Certificate89H8Core.score168_24, Erdos23Certificate89H8Core.score168_25, Erdos23Certificate89H8Core.score168_26, Erdos23Certificate89H8Core.score168_27]
  decide +kernel

end Erdos23Certificate89H8

