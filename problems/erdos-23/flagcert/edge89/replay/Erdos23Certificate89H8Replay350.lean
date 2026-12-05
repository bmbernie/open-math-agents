import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B350 : Matrix 8 := fromRows 8 #[70, 57, 57, 70, 134, 6, 137, 80]

def tags350_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK350_2 : checkFootprintTags B350 2 tags350_2 = true := by decide +kernel
theorem labelsOK350_2 : checkTagLabels models2 tags350_2 = true := by decide +kernel

def tags350_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [4, 7, 0]), (1, [0, 6, 5]), (0, [0, 5, 7]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (3, [4, 1, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [4, 7, 3]), (1, [3, 6, 5]), (0, [3, 5, 7]), (3, [6, 3, 7]), (0, [4, 5, 6]), (1, [4, 7, 5]), (3, [7, 4, 6]), (1, [6, 7, 5])]
theorem tagsOK350_3 : checkFootprintTags B350 3 tags350_3 = true := by decide +kernel
theorem labelsOK350_3 : checkTagLabels models3 tags350_3 = true := by decide +kernel

def tags350_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (13, [1, 4, 7, 0]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (13, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [2, 4, 7, 0]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (13, [0, 6, 7, 2]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (1, [4, 7, 0, 3]), (3, [6, 0, 3, 5]), (0, [0, 3, 5, 7]), (11, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (1, [4, 7, 0, 5]), (13, [6, 7, 4, 0]), (3, [6, 0, 7, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (13, [1, 4, 7, 3]), (13, [1, 3, 6, 5]), (3, [1, 3, 5, 7]), (13, [3, 6, 7, 1]), (3, [1, 4, 5, 6]), (13, [1, 4, 7, 5]), (13, [4, 7, 6, 1]), (12, [1, 6, 7, 5]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (13, [2, 4, 7, 3]), (13, [2, 3, 6, 5]), (3, [2, 3, 5, 7]), (13, [3, 6, 7, 2]), (3, [2, 4, 5, 6]), (13, [2, 4, 7, 5]), (13, [4, 7, 6, 2]), (12, [2, 6, 7, 5]), (1, [3, 6, 4, 5]), (1, [4, 7, 3, 5]), (13, [6, 7, 4, 3]), (3, [6, 3, 7, 5]), (3, [7, 4, 6, 5])]
theorem tagsOK350_4 : checkFootprintTags B350 4 tags350_4 = true := by decide +kernel
theorem labelsOK350_4 : checkTagLabels models4 tags350_4 = true := by decide +kernel

def tags350_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (3302, [1, 2, 4, 7, 0, 3]), (3576, [0, 3, 5, 1, 2, 6]), (222, [1, 2, 0, 3, 5, 7]), (3302, [0, 3, 6, 7, 1, 2]), (3302, [1, 2, 0, 6, 4, 5]), (3302, [1, 2, 4, 7, 0, 5]), (3308, [0, 4, 7, 6, 1, 2]), (3298, [0, 5, 6, 7, 1, 2]), (1118, [1, 6, 0, 3, 4, 5]), (1101, [1, 4, 7, 0, 3, 5]), (3308, [1, 6, 7, 4, 0, 3]), (1182, [1, 6, 0, 3, 7, 5]), (1260, [1, 6, 7, 4, 0, 5]), (1118, [2, 6, 0, 3, 4, 5]), (1101, [2, 4, 7, 0, 3, 5]), (3308, [2, 6, 7, 4, 0, 3]), (1182, [2, 6, 0, 3, 7, 5]), (1260, [2, 6, 7, 4, 0, 5]), (77, [6, 7, 4, 0, 3, 5]), (3302, [1, 2, 3, 6, 4, 5]), (3302, [1, 2, 4, 7, 3, 5]), (3308, [3, 4, 7, 6, 1, 2]), (3298, [3, 5, 6, 7, 1, 2]), (3298, [4, 5, 7, 6, 1, 2]), (1260, [1, 6, 7, 4, 3, 5]), (1260, [2, 6, 7, 4, 3, 5])]
theorem tagsOK350_6 : checkFootprintTags B350 6 tags350_6 = true := by decide +kernel
theorem labelsOK350_6 : checkTagLabels models6 tags350_6 = true := by decide +kernel


theorem score350_0 : Erdos23Certificate89H8.block0 B350 = (-47540796594370168320000000000000) := by decide +kernel


theorem score350_1 : fastTagged1 B350 tags350_4 + 0 = (-8467178670659572646176806128640) := by decide +kernel


theorem score350_2 : Erdos23Certificate89H8.independentPairScore B350 + (tg3 B350 tags350_6 + 0) = (0) := by decide +kernel


theorem score350_3 : fastTagged4 B350 tags350_4 + 0 = (-139573106458017128323230840960) := by decide +kernel


theorem score350_4 : taggedBlock4 B350 tags350_6 = (6228742864912569470234281824000) := by decide +kernel


theorem score350_5 : Erdos23Certificate89H8.block5 B350 = (2826198112825422720000000000000) := by decide +kernel


theorem score350_6 : taggedBlock6 B350 tags350_6 = (25603665938864048803030179840000) := by decide +kernel


theorem score350_7 : taggedBlock7 B350 tags350_6 = (0) := by decide +kernel


theorem score350_8 : fastTagged15 B350 tags350_4 + 0 = (-12619792453876886444502467134080) := by decide +kernel


theorem score350_9 : taggedBlock9 B350 tags350_6 = (0) := by decide +kernel


theorem score350_10 : fastTagged21 B350 tags350_4 + 0 = (-6908629903720588740116475095040) := by decide +kernel


theorem score350_11 : taggedBlock11 B350 tags350_6 = (-11041736293993690964341910016000) := by decide +kernel


theorem score350_12 : taggedBlock12 B350 tags350_6 = (2423268885655094400000000000000) := by decide +kernel


theorem score350_13 : fastTagged29 B350 tags350_3 + 0 = (6362880734517462922900888339200) := by decide +kernel


theorem score350_14 : fastTagged30 B350 tags350_4 + 0 = (-12372422014617482399426981579520) := by decide +kernel


theorem score350_15 : fastTagged31 B350 tags350_4 + 0 = (3181924713355460139859479072000) := by decide +kernel


theorem score350_16 : taggedBlock16 B350 tags350_6 = (-825678174022289280000000000000) := by decide +kernel


theorem score350_17 : fastTagged37 B350 tags350_3 + 0 = (17101995515225649177532077340800) := by decide +kernel


theorem score350_18 : taggedBlock18 B350 tags350_6 = (50226143609477848320000000000000) := by decide +kernel


theorem score350_19 : fastTagged43 B350 tags350_4 + 0 = (12183487723468116056777249295360) := by decide +kernel


theorem score350_20 : taggedBlock20 B350 tags350_6 = (23390839904328388800000000000000) := by decide +kernel


theorem score350_21 : fastTagged48 B350 tags350_3 + 0 = (-7498423228446125843947689456000) := by decide +kernel


theorem score350_22 : fastTagged49 B350 tags350_2 + 0 = (556211966231215526637879936000) := by decide +kernel


theorem score350_23 : taggedBlock23 B350 tags350_6 = (-1567362215178587520000000000000) := by decide +kernel


theorem score350_24 : fastTagged51 B350 tags350_2 + 0 = (769966728034511943395433388800) := by decide +kernel


theorem score350_25 : Erdos23Certificate89H8.block25 B350 = (-17085271414290976512000000000000) := by decide +kernel


theorem score350_26 : taggedBlock26 B350 tags350_6 = (0) := by decide +kernel


theorem score350_27 : Erdos23Certificate89H8.compressedBlock27 B350 = (-24888960275525438400000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked350 : score (Erdos23Enumeration.matrix 8 0xa0499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B350 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B350 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B350 x y = Erdos23Certificate89H8Core.B350 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B350 symmetric Erdos23Certificate89H8Core.tags350_2  Erdos23Certificate89H8Core.tags350_3  Erdos23Certificate89H8Core.tags350_4  Erdos23Certificate89H8Core.tags350_6
    Erdos23Certificate89H8Core.tagsOK350_2 Erdos23Certificate89H8Core.labelsOK350_2 Erdos23Certificate89H8Core.tagsOK350_3 Erdos23Certificate89H8Core.labelsOK350_3 Erdos23Certificate89H8Core.tagsOK350_4 Erdos23Certificate89H8Core.labelsOK350_4 Erdos23Certificate89H8Core.tagsOK350_6 Erdos23Certificate89H8Core.labelsOK350_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score350_0, Erdos23Certificate89H8Core.score350_1, Erdos23Certificate89H8Core.score350_2, Erdos23Certificate89H8Core.score350_3, Erdos23Certificate89H8Core.score350_4, Erdos23Certificate89H8Core.score350_5, Erdos23Certificate89H8Core.score350_6, Erdos23Certificate89H8Core.score350_7, Erdos23Certificate89H8Core.score350_8, Erdos23Certificate89H8Core.score350_9, Erdos23Certificate89H8Core.score350_10, Erdos23Certificate89H8Core.score350_11, Erdos23Certificate89H8Core.score350_12, Erdos23Certificate89H8Core.score350_13, Erdos23Certificate89H8Core.score350_14, Erdos23Certificate89H8Core.score350_15, Erdos23Certificate89H8Core.score350_16, Erdos23Certificate89H8Core.score350_17, Erdos23Certificate89H8Core.score350_18, Erdos23Certificate89H8Core.score350_19, Erdos23Certificate89H8Core.score350_20, Erdos23Certificate89H8Core.score350_21, Erdos23Certificate89H8Core.score350_22, Erdos23Certificate89H8Core.score350_23, Erdos23Certificate89H8Core.score350_24, Erdos23Certificate89H8Core.score350_25, Erdos23Certificate89H8Core.score350_26, Erdos23Certificate89H8Core.score350_27]
  decide +kernel

end Erdos23Certificate89H8
