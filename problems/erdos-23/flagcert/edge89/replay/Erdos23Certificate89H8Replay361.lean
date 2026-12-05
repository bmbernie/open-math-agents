import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B361 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 70, 9, 16, 0]

def tags361_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK361_2 : checkFootprintTags B361 2 tags361_2 = true := by decide +kernel
theorem labelsOK361_2 : checkTagLabels models2 tags361_2 = true := by decide +kernel

def tags361_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [4, 6, 0]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (0, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK361_3 : checkFootprintTags B361 3 tags361_3 = true := by decide +kernel
theorem labelsOK361_3 : checkTagLabels models3 tags361_3 = true := by decide +kernel

def tags361_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [1, 4, 6, 0]), (3, [1, 0, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [2, 4, 6, 0]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (1, [4, 6, 0, 3]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (12, [0, 4, 6, 5]), (1, [0, 5, 4, 7]), (1, [4, 6, 0, 7]), (1, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (3, [4, 1, 6, 5]), (1, [1, 4, 5, 7]), (3, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (3, [4, 2, 6, 5]), (1, [2, 4, 5, 7]), (3, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (12, [3, 4, 6, 5]), (1, [3, 5, 4, 7]), (1, [4, 6, 3, 7]), (1, [3, 5, 6, 7]), (1, [4, 6, 5, 7])]
theorem tagsOK361_4 : checkFootprintTags B361 4 tags361_4 = true := by decide +kernel
theorem labelsOK361_4 : checkTagLabels models4 tags361_4 = true := by decide +kernel

def tags361_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 4, 6, 0, 3]), (222, [1, 2, 0, 3, 4, 7]), (222, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (30, [0, 3, 1, 2, 6, 7]), (1182, [0, 4, 1, 2, 6, 5]), (94, [0, 4, 1, 2, 5, 7]), (94, [4, 0, 1, 2, 6, 7]), (11, [0, 1, 2, 5, 6, 7]), (3298, [1, 5, 4, 6, 0, 3]), (94, [1, 5, 0, 3, 4, 7]), (77, [1, 4, 6, 0, 3, 7]), (30, [0, 3, 1, 5, 6, 7]), (86, [0, 4, 1, 6, 5, 7]), (3298, [2, 5, 4, 6, 0, 3]), (94, [2, 5, 0, 3, 4, 7]), (77, [2, 4, 6, 0, 3, 7]), (30, [0, 3, 2, 5, 6, 7]), (86, [0, 4, 2, 6, 5, 7]), (76, [5, 4, 6, 0, 3, 7]), (1182, [3, 4, 1, 2, 6, 5]), (94, [3, 4, 1, 2, 5, 7]), (94, [4, 3, 1, 2, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (11, [4, 1, 2, 6, 5, 7]), (86, [3, 4, 1, 6, 5, 7]), (86, [3, 4, 2, 6, 5, 7])]
theorem tagsOK361_6 : checkFootprintTags B361 6 tags361_6 = true := by decide +kernel
theorem labelsOK361_6 : checkTagLabels models6 tags361_6 = true := by decide +kernel


theorem score361_0 : Erdos23Certificate89H8.block0 B361 = (-8924626075477432320000000000000) := by decide +kernel


theorem score361_1 : fastTagged1 B361 tags361_4 + 0 = (1168945833593899611749056440960) := by decide +kernel


theorem score361_2 : Erdos23Certificate89H8.independentPairScore B361 + (tg3 B361 tags361_6 + 0) = (0) := by decide +kernel


theorem score361_3 : fastTagged4 B361 tags361_4 + 0 = (3779020390118591959456381062720) := by decide +kernel


theorem score361_4 : taggedBlock4 B361 tags361_6 = (-4389453125841225272280002784000) := by decide +kernel


theorem score361_5 : Erdos23Certificate89H8.block5 B361 = (-132653207740838400000000000000) := by decide +kernel


theorem score361_6 : taggedBlock6 B361 tags361_6 = (5864485293435042399851066880000) := by decide +kernel


theorem score361_7 : taggedBlock7 B361 tags361_6 = (0) := by decide +kernel


theorem score361_8 : fastTagged15 B361 tags361_4 + 0 = (-1778337440505524867666962682880) := by decide +kernel


theorem score361_9 : taggedBlock9 B361 tags361_6 = (11608094815077277440000000000000) := by decide +kernel


theorem score361_10 : fastTagged21 B361 tags361_4 + 0 = (-2481825399060579430617818357760) := by decide +kernel


theorem score361_11 : taggedBlock11 B361 tags361_6 = (-4751318477370323011613999616000) := by decide +kernel


theorem score361_12 : taggedBlock12 B361 tags361_6 = (-9888357499325585280000000000000) := by decide +kernel


theorem score361_13 : fastTagged29 B361 tags361_3 + 0 = (332436419572135459519452729600) := by decide +kernel


theorem score361_14 : fastTagged30 B361 tags361_4 + 0 = (140405012082178751587970949120) := by decide +kernel


theorem score361_15 : fastTagged31 B361 tags361_4 + 0 = (8200482630441184569808535727360) := by decide +kernel


theorem score361_16 : taggedBlock16 B361 tags361_6 = (-1959885111247565040000000000000) := by decide +kernel


theorem score361_17 : fastTagged37 B361 tags361_3 + 0 = (-1987383502740631197903910070400) := by decide +kernel


theorem score361_18 : taggedBlock18 B361 tags361_6 = (0) := by decide +kernel


theorem score361_19 : fastTagged43 B361 tags361_4 + 0 = (-8260025567685911922908464462080) := by decide +kernel


theorem score361_20 : taggedBlock20 B361 tags361_6 = (15537212393029367040000000000000) := by decide +kernel


theorem score361_21 : fastTagged48 B361 tags361_3 + 0 = (-5139046011440671091874688329600) := by decide +kernel


theorem score361_22 : fastTagged49 B361 tags361_2 + 0 = (-3950308561874634348077481408000) := by decide +kernel


theorem score361_23 : taggedBlock23 B361 tags361_6 = (0) := by decide +kernel


theorem score361_24 : fastTagged51 B361 tags361_2 + 0 = (2977231872780446805666678412800) := by decide +kernel


theorem score361_25 : Erdos23Certificate89H8.block25 B361 = (2459096990967044736000000000000) := by decide +kernel


theorem score361_26 : taggedBlock26 B361 tags361_6 = (0) := by decide +kernel


theorem score361_27 : Erdos23Certificate89H8.compressedBlock27 B361 = (-1468831012496749440000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked361 : score (Erdos23Enumeration.matrix 8 0x825b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B361 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B361 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B361 x y = Erdos23Certificate89H8Core.B361 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B361 symmetric Erdos23Certificate89H8Core.tags361_2  Erdos23Certificate89H8Core.tags361_3  Erdos23Certificate89H8Core.tags361_4  Erdos23Certificate89H8Core.tags361_6
    Erdos23Certificate89H8Core.tagsOK361_2 Erdos23Certificate89H8Core.labelsOK361_2 Erdos23Certificate89H8Core.tagsOK361_3 Erdos23Certificate89H8Core.labelsOK361_3 Erdos23Certificate89H8Core.tagsOK361_4 Erdos23Certificate89H8Core.labelsOK361_4 Erdos23Certificate89H8Core.tagsOK361_6 Erdos23Certificate89H8Core.labelsOK361_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score361_0, Erdos23Certificate89H8Core.score361_1, Erdos23Certificate89H8Core.score361_2, Erdos23Certificate89H8Core.score361_3, Erdos23Certificate89H8Core.score361_4, Erdos23Certificate89H8Core.score361_5, Erdos23Certificate89H8Core.score361_6, Erdos23Certificate89H8Core.score361_7, Erdos23Certificate89H8Core.score361_8, Erdos23Certificate89H8Core.score361_9, Erdos23Certificate89H8Core.score361_10, Erdos23Certificate89H8Core.score361_11, Erdos23Certificate89H8Core.score361_12, Erdos23Certificate89H8Core.score361_13, Erdos23Certificate89H8Core.score361_14, Erdos23Certificate89H8Core.score361_15, Erdos23Certificate89H8Core.score361_16, Erdos23Certificate89H8Core.score361_17, Erdos23Certificate89H8Core.score361_18, Erdos23Certificate89H8Core.score361_19, Erdos23Certificate89H8Core.score361_20, Erdos23Certificate89H8Core.score361_21, Erdos23Certificate89H8Core.score361_22, Erdos23Certificate89H8Core.score361_23, Erdos23Certificate89H8Core.score361_24, Erdos23Certificate89H8Core.score361_25, Erdos23Certificate89H8Core.score361_26, Erdos23Certificate89H8Core.score361_27]
  decide +kernel

end Erdos23Certificate89H8
