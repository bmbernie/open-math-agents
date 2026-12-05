import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B402 : Matrix 8 := fromRows 8 #[102, 25, 25, 102, 102, 25, 25, 0]

def tags402_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK402_2 : checkFootprintTags B402 2 tags402_2 = true := by decide +kernel
theorem labelsOK402_2 : checkTagLabels models2 tags402_2 = true := by decide +kernel

def tags402_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (3, [6, 0, 3]), (0, [0, 3, 7]), (3, [5, 0, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (3, [6, 3, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (1, [3, 5, 7]), (1, [3, 6, 7]), (3, [4, 5, 6]), (1, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK402_3 : checkFootprintTags B402 3 tags402_3 = true := by decide +kernel
theorem labelsOK402_3 : checkTagLabels models3 tags402_3 = true := by decide +kernel

def tags402_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (30, [0, 4, 1, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (30, [0, 4, 2, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (11, [6, 0, 3, 4]), (0, [0, 3, 4, 7]), (30, [0, 3, 5, 6]), (3, [5, 0, 3, 7]), (3, [6, 0, 3, 7]), (30, [0, 4, 5, 6]), (3, [5, 0, 4, 7]), (3, [6, 0, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (30, [1, 5, 3, 4]), (30, [1, 6, 3, 4]), (3, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (3, [3, 1, 6, 7]), (11, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (3, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (30, [2, 5, 3, 4]), (30, [2, 6, 3, 4]), (3, [2, 3, 4, 7]), (11, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (3, [3, 2, 6, 7]), (11, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (3, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (30, [3, 4, 5, 6]), (3, [5, 3, 4, 7]), (3, [6, 3, 4, 7]), (3, [3, 5, 6, 7]), (3, [4, 5, 6, 7])]
theorem tagsOK402_4 : checkFootprintTags B402 4 tags402_4 = true := by decide +kernel
theorem labelsOK402_4 : checkTagLabels models4 tags402_4 = true := by decide +kernel

def tags402_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (7672, [0, 3, 4, 1, 2, 6]), (222, [1, 2, 0, 3, 4, 7]), (3294, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (222, [0, 3, 1, 2, 6, 7]), (3294, [0, 4, 1, 2, 5, 6]), (222, [0, 4, 1, 2, 5, 7]), (222, [0, 4, 1, 2, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (7672, [0, 3, 4, 1, 5, 6]), (222, [1, 5, 0, 3, 4, 7]), (222, [1, 6, 0, 3, 4, 7]), (222, [0, 3, 1, 5, 6, 7]), (222, [0, 4, 1, 5, 6, 7]), (7672, [0, 3, 4, 2, 5, 6]), (222, [2, 5, 0, 3, 4, 7]), (222, [2, 6, 0, 3, 4, 7]), (222, [0, 3, 2, 5, 6, 7]), (222, [0, 4, 2, 5, 6, 7]), (222, [5, 6, 0, 3, 4, 7]), (3294, [3, 4, 1, 2, 5, 6]), (222, [3, 4, 1, 2, 5, 7]), (222, [3, 4, 1, 2, 6, 7]), (75, [3, 1, 2, 5, 6, 7]), (75, [4, 1, 2, 5, 6, 7]), (222, [3, 4, 1, 5, 6, 7]), (222, [3, 4, 2, 5, 6, 7])]
theorem tagsOK402_6 : checkFootprintTags B402 6 tags402_6 = true := by decide +kernel
theorem labelsOK402_6 : checkTagLabels models6 tags402_6 = true := by decide +kernel


theorem score402_0 : Erdos23Certificate89H8.block0 B402 = (-47540796594370168320000000000000) := by decide +kernel


theorem score402_1 : fastTagged1 B402 tags402_4 + 0 = (0) := by decide +kernel


theorem score402_2 : Erdos23Certificate89H8.independentPairScore B402 + (tg3 B402 tags402_6 + 0) = (0) := by decide +kernel


theorem score402_3 : fastTagged4 B402 tags402_4 + 0 = (-2793373531637735671855907846400) := by decide +kernel


theorem score402_4 : taggedBlock4 B402 tags402_6 = (0) := by decide +kernel


theorem score402_5 : Erdos23Certificate89H8.block5 B402 = (-10493455693396515840000000000000) := by decide +kernel


theorem score402_6 : taggedBlock6 B402 tags402_6 = (-23689574087399560957719674880000) := by decide +kernel


theorem score402_7 : taggedBlock7 B402 tags402_6 = (0) := by decide +kernel


theorem score402_8 : fastTagged15 B402 tags402_4 + 0 = (18694956487639531993295765045760) := by decide +kernel


theorem score402_9 : taggedBlock9 B402 tags402_6 = (0) := by decide +kernel


theorem score402_10 : fastTagged21 B402 tags402_4 + 0 = (0) := by decide +kernel


theorem score402_11 : taggedBlock11 B402 tags402_6 = (0) := by decide +kernel


theorem score402_12 : taggedBlock12 B402 tags402_6 = (0) := by decide +kernel


theorem score402_13 : fastTagged29 B402 tags402_3 + 0 = (0) := by decide +kernel


theorem score402_14 : fastTagged30 B402 tags402_4 + 0 = (0) := by decide +kernel


theorem score402_15 : fastTagged31 B402 tags402_4 + 0 = (-13831072022183026299842000010240) := by decide +kernel


theorem score402_16 : taggedBlock16 B402 tags402_6 = (0) := by decide +kernel


theorem score402_17 : fastTagged37 B402 tags402_3 + 0 = (-30674592248900490055663503667200) := by decide +kernel


theorem score402_18 : taggedBlock18 B402 tags402_6 = (53589111836064535525639477248000) := by decide +kernel


theorem score402_19 : fastTagged43 B402 tags402_4 + 0 = (137082590981707498587850715297280) := by decide +kernel


theorem score402_20 : taggedBlock20 B402 tags402_6 = (-19429938383017155840000000000000) := by decide +kernel


theorem score402_21 : fastTagged48 B402 tags402_3 + 0 = (-9552613653291655604745073324800) := by decide +kernel


theorem score402_22 : fastTagged49 B402 tags402_2 + 0 = (-12613572096183009038730956544000) := by decide +kernel


theorem score402_23 : taggedBlock23 B402 tags402_6 = (0) := by decide +kernel


theorem score402_24 : fastTagged51 B402 tags402_2 + 0 = (324199103222640852029648563200) := by decide +kernel


theorem score402_25 : Erdos23Certificate89H8.block25 B402 = (-84459663450607915008000000000000) := by decide +kernel


theorem score402_26 : taggedBlock26 B402 tags402_6 = (0) := by decide +kernel


theorem score402_27 : Erdos23Certificate89H8.compressedBlock27 B402 = (713421864374345280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked402 : score (Erdos23Enumeration.matrix 8 0xce5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B402 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B402 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B402 x y = Erdos23Certificate89H8Core.B402 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B402 symmetric Erdos23Certificate89H8Core.tags402_2  Erdos23Certificate89H8Core.tags402_3  Erdos23Certificate89H8Core.tags402_4  Erdos23Certificate89H8Core.tags402_6
    Erdos23Certificate89H8Core.tagsOK402_2 Erdos23Certificate89H8Core.labelsOK402_2 Erdos23Certificate89H8Core.tagsOK402_3 Erdos23Certificate89H8Core.labelsOK402_3 Erdos23Certificate89H8Core.tagsOK402_4 Erdos23Certificate89H8Core.labelsOK402_4 Erdos23Certificate89H8Core.tagsOK402_6 Erdos23Certificate89H8Core.labelsOK402_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score402_0, Erdos23Certificate89H8Core.score402_1, Erdos23Certificate89H8Core.score402_2, Erdos23Certificate89H8Core.score402_3, Erdos23Certificate89H8Core.score402_4, Erdos23Certificate89H8Core.score402_5, Erdos23Certificate89H8Core.score402_6, Erdos23Certificate89H8Core.score402_7, Erdos23Certificate89H8Core.score402_8, Erdos23Certificate89H8Core.score402_9, Erdos23Certificate89H8Core.score402_10, Erdos23Certificate89H8Core.score402_11, Erdos23Certificate89H8Core.score402_12, Erdos23Certificate89H8Core.score402_13, Erdos23Certificate89H8Core.score402_14, Erdos23Certificate89H8Core.score402_15, Erdos23Certificate89H8Core.score402_16, Erdos23Certificate89H8Core.score402_17, Erdos23Certificate89H8Core.score402_18, Erdos23Certificate89H8Core.score402_19, Erdos23Certificate89H8Core.score402_20, Erdos23Certificate89H8Core.score402_21, Erdos23Certificate89H8Core.score402_22, Erdos23Certificate89H8Core.score402_23, Erdos23Certificate89H8Core.score402_24, Erdos23Certificate89H8Core.score402_25, Erdos23Certificate89H8Core.score402_26, Erdos23Certificate89H8Core.score402_27]
  decide +kernel

end Erdos23Certificate89H8
