import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B180 : Matrix 8 := fromRows 8 #[70, 41, 49, 82, 140, 134, 9, 48]

def tags180_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK180_2 : checkFootprintTags B180 2 tags180_2 = true := by decide +kernel
theorem labelsOK180_2 : checkTagLabels models2 tags180_2 = true := by decide +kernel

def tags180_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [4, 7, 0]), (1, [0, 6, 5]), (1, [5, 7, 0]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [4, 7, 1]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [3, 6, 2]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (1, [2, 5, 6]), (3, [5, 2, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (3, [4, 3, 7]), (1, [3, 6, 5]), (1, [5, 7, 3]), (1, [3, 6, 7]), (0, [4, 5, 6]), (3, [7, 4, 5]), (1, [4, 7, 6]), (1, [5, 7, 6])]
theorem tagsOK180_3 : checkFootprintTags B180 3 tags180_3 = true := by decide +kernel
theorem labelsOK180_3 : checkTagLabels models3 tags180_3 = true := by decide +kernel

def tags180_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (12, [0, 4, 7, 1]), (13, [0, 1, 5, 6]), (13, [1, 5, 7, 0]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [0, 6, 3, 2]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [2, 4, 7, 0]), (13, [0, 2, 5, 6]), (13, [2, 5, 7, 0]), (3, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (13, [3, 6, 0, 4]), (3, [4, 3, 7, 0]), (3, [6, 0, 3, 5]), (1, [5, 7, 0, 3]), (3, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (3, [7, 4, 5, 0]), (12, [0, 4, 7, 6]), (12, [0, 5, 7, 6]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (3, [3, 1, 6, 2]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (3, [4, 2, 7, 1]), (3, [5, 1, 2, 6]), (11, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (13, [3, 4, 7, 1]), (13, [1, 3, 6, 5]), (13, [1, 5, 7, 3]), (3, [3, 1, 6, 7]), (1, [1, 5, 4, 6]), (13, [5, 7, 4, 1]), (1, [4, 7, 1, 6]), (3, [5, 1, 7, 6]), (13, [2, 4, 3, 5]), (13, [3, 4, 2, 6]), (11, [4, 2, 3, 7]), (12, [2, 3, 6, 5]), (3, [5, 2, 7, 3]), (1, [3, 6, 2, 7]), (3, [2, 4, 5, 6]), (30, [2, 7, 4, 5]), (3, [4, 2, 7, 6]), (3, [5, 2, 7, 6]), (3, [3, 4, 6, 5]), (13, [4, 7, 5, 3]), (13, [3, 4, 7, 6]), (12, [3, 5, 7, 6]), (3, [7, 4, 5, 6])]
theorem tagsOK180_4 : checkFootprintTags B180 4 tags180_4 = true := by decide +kernel
theorem labelsOK180_4 : checkTagLabels models4 tags180_4 = true := by decide +kernel

def tags180_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [0, 3, 4, 2, 1, 6]), (1260, [4, 0, 1, 3, 2, 7]), (3448, [0, 3, 5, 1, 2, 6]), (1197, [1, 5, 2, 0, 7, 3]), (94, [0, 3, 1, 6, 2, 7]), (1197, [0, 2, 5, 1, 4, 6]), (3448, [2, 1, 7, 5, 4, 0]), (1110, [0, 4, 2, 7, 1, 6]), (1182, [0, 5, 1, 2, 7, 6]), (1197, [1, 3, 6, 0, 4, 5]), (1260, [1, 4, 7, 5, 3, 0]), (3298, [3, 0, 4, 7, 1, 6]), (3298, [1, 6, 5, 7, 0, 3]), (1196, [0, 7, 5, 1, 4, 6]), (1260, [2, 3, 6, 0, 4, 5]), (1197, [2, 4, 7, 5, 3, 0]), (1260, [4, 0, 6, 3, 2, 7]), (1196, [5, 6, 0, 2, 3, 7]), (3298, [2, 7, 0, 6, 4, 5]), (1196, [6, 7, 4, 3, 5, 0]), (1260, [3, 2, 5, 1, 4, 6]), (3308, [4, 5, 1, 3, 2, 7]), (1109, [3, 4, 2, 7, 1, 6]), (1110, [5, 3, 1, 6, 2, 7]), (94, [5, 4, 2, 7, 1, 6]), (1260, [3, 5, 7, 4, 1, 6]), (3298, [4, 5, 3, 6, 2, 7])]
theorem tagsOK180_6 : checkFootprintTags B180 6 tags180_6 = true := by decide +kernel
theorem labelsOK180_6 : checkTagLabels models6 tags180_6 = true := by decide +kernel


theorem score180_0 : Erdos23Certificate89H8.block0 B180 = (-34668739754739256320000000000000) := by decide +kernel


theorem score180_1 : fastTagged1 B180 tags180_4 + 0 = (8769270568516602988213273115520) := by decide +kernel


theorem score180_2 : Erdos23Certificate89H8.independentPairScore B180 + (tg3 B180 tags180_6 + 0) = (0) := by decide +kernel


theorem score180_3 : fastTagged4 B180 tags180_4 + 0 = (-183609096585198915329835111360) := by decide +kernel


theorem score180_4 : taggedBlock4 B180 tags180_6 = (0) := by decide +kernel


theorem score180_5 : Erdos23Certificate89H8.block5 B180 = (-85578927825726720000000000000) := by decide +kernel


theorem score180_6 : taggedBlock6 B180 tags180_6 = (86539373207855107332655306752000) := by decide +kernel


theorem score180_7 : taggedBlock7 B180 tags180_6 = (0) := by decide +kernel


theorem score180_8 : fastTagged15 B180 tags180_4 + 0 = (12514183403173018911426059873280) := by decide +kernel


theorem score180_9 : taggedBlock9 B180 tags180_6 = (-30312578631248020800000000000000) := by decide +kernel


theorem score180_10 : fastTagged21 B180 tags180_4 + 0 = (-3578896821413155655935221638400) := by decide +kernel


theorem score180_11 : taggedBlock11 B180 tags180_6 = (-21371694842185016705825758848000) := by decide +kernel


theorem score180_12 : taggedBlock12 B180 tags180_6 = (-747347250083054158973324736000) := by decide +kernel


theorem score180_13 : memoGram29 B180 tags180_3 + 0 = (11010281802140384455115208153600) := by decide +kernel


theorem score180_14 : fastTagged30 B180 tags180_4 + 0 = (-4566519819111145812862749027840) := by decide +kernel


theorem score180_15 : fastTagged31 B180 tags180_4 + 0 = (-1940025263193175061226135563520) := by decide +kernel


theorem score180_16 : taggedBlock16 B180 tags180_6 = (246817140951427200000000000000) := by decide +kernel


theorem score180_17 : memoGram37 B180 tags180_3 + 0 = (23220846202967342464955298278400) := by decide +kernel


theorem score180_18 : taggedBlock18 B180 tags180_6 = (1937206401893199360000000000000) := by decide +kernel


theorem score180_19 : fastTagged43 B180 tags180_4 + 0 = (-2587276339896245788596005544960) := by decide +kernel


theorem score180_20 : taggedBlock20 B180 tags180_6 = (-5549482380117392640000000000000) := by decide +kernel


theorem score180_21 : memoGram48 B180 tags180_3 + 0 = (-1919432551546674492477916166400) := by decide +kernel


theorem score180_22 : quadFast49 B180 tags180_2 + 0 = (-461607301903737507095571840000) := by decide +kernel


theorem score180_23 : taggedBlock23 B180 tags180_6 = (0) := by decide +kernel


theorem score180_24 : memoGram51 B180 tags180_2 + 0 = (2188530864797912103330635558400) := by decide +kernel


theorem score180_25 : Erdos23Certificate89H8.block25 B180 = (-25468218485604728064000000000000) := by decide +kernel


theorem score180_26 : taggedBlock26 B180 tags180_6 = (0) := by decide +kernel


theorem score180_27 : Erdos23Certificate89H8.compressedBlock27 B180 = (-13099856441065511040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked180 : score (Erdos23Enumeration.matrix 8 0x6049b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B180 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B180 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B180 x y = Erdos23Certificate89H8Core.B180 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B180 symmetric Erdos23Certificate89H8Core.tags180_2  Erdos23Certificate89H8Core.tags180_3  Erdos23Certificate89H8Core.tags180_4  Erdos23Certificate89H8Core.tags180_6
    Erdos23Certificate89H8Core.tagsOK180_2 Erdos23Certificate89H8Core.labelsOK180_2 Erdos23Certificate89H8Core.tagsOK180_3 Erdos23Certificate89H8Core.labelsOK180_3 Erdos23Certificate89H8Core.tagsOK180_4 Erdos23Certificate89H8Core.labelsOK180_4 Erdos23Certificate89H8Core.tagsOK180_6 Erdos23Certificate89H8Core.labelsOK180_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score180_0, Erdos23Certificate89H8Core.score180_1, Erdos23Certificate89H8Core.score180_2, Erdos23Certificate89H8Core.score180_3, Erdos23Certificate89H8Core.score180_4, Erdos23Certificate89H8Core.score180_5, Erdos23Certificate89H8Core.score180_6, Erdos23Certificate89H8Core.score180_7, Erdos23Certificate89H8Core.score180_8, Erdos23Certificate89H8Core.score180_9, Erdos23Certificate89H8Core.score180_10, Erdos23Certificate89H8Core.score180_11, Erdos23Certificate89H8Core.score180_12, Erdos23Certificate89H8Core.score180_13, Erdos23Certificate89H8Core.score180_14, Erdos23Certificate89H8Core.score180_15, Erdos23Certificate89H8Core.score180_16, Erdos23Certificate89H8Core.score180_17, Erdos23Certificate89H8Core.score180_18, Erdos23Certificate89H8Core.score180_19, Erdos23Certificate89H8Core.score180_20, Erdos23Certificate89H8Core.score180_21, Erdos23Certificate89H8Core.score180_22, Erdos23Certificate89H8Core.score180_23, Erdos23Certificate89H8Core.score180_24, Erdos23Certificate89H8Core.score180_25, Erdos23Certificate89H8Core.score180_26, Erdos23Certificate89H8Core.score180_27]
  decide +kernel

end Erdos23Certificate89H8


