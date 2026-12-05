import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B140 : Matrix 8 := fromRows 8 #[38, 73, 17, 18, 12, 193, 34, 32]

def tags140_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK140_2 : checkFootprintTags B140 2 tags140_2 = true := by decide +kernel
theorem labelsOK140_2 : checkTagLabels models2 tags140_2 = true := by decide +kernel

def tags140_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (3, [5, 0, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [6, 1, 5]), (1, [5, 7, 1]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [5, 7, 4]), (0, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK140_3 : checkFootprintTags B140 3 tags140_3 = true := by decide +kernel
theorem labelsOK140_3 : checkTagLabels models3 tags140_3 = true := by decide +kernel

def tags140_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (30, [0, 6, 1, 5]), (13, [0, 5, 7, 1]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (13, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (3, [5, 0, 6, 3]), (3, [5, 0, 7, 3]), (0, [0, 3, 6, 7]), (3, [5, 0, 6, 4]), (3, [5, 0, 7, 4]), (0, [0, 4, 6, 7]), (11, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (1, [2, 4, 1, 7]), (3, [6, 1, 5, 2]), (1, [5, 7, 1, 2]), (1, [1, 6, 2, 7]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 6, 5, 3]), (12, [1, 5, 7, 3]), (3, [1, 3, 6, 7]), (3, [6, 1, 5, 4]), (1, [5, 7, 1, 4]), (1, [1, 6, 4, 7]), (13, [5, 6, 1, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (1, [5, 7, 2, 3]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (12, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (3, [5, 6, 7, 2]), (12, [3, 5, 6, 4]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (3, [5, 6, 7, 3]), (3, [5, 6, 7, 4])]
theorem tagsOK140_4 : checkFootprintTags B140 4 tags140_4 = true := by decide +kernel
theorem labelsOK140_4 : checkTagLabels models4 tags140_4 = true := by decide +kernel

def tags140_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (236, [0, 3, 4, 2, 1, 7]), (1197, [0, 1, 6, 5, 3, 2]), (1187, [0, 1, 5, 7, 3, 2]), (77, [1, 0, 2, 3, 6, 7]), (3298, [0, 6, 2, 4, 1, 5]), (1187, [0, 2, 5, 7, 4, 1]), (86, [1, 2, 0, 4, 6, 7]), (1197, [0, 5, 6, 1, 7, 2]), (3298, [1, 5, 3, 4, 0, 6]), (1196, [3, 5, 0, 1, 7, 4]), (77, [1, 3, 4, 0, 6, 7]), (1182, [1, 5, 0, 6, 7, 3]), (94, [5, 1, 0, 6, 7, 4]), (1196, [4, 5, 0, 2, 6, 3]), (1196, [4, 5, 0, 2, 7, 3]), (13, [2, 4, 3, 0, 6, 7]), (77, [5, 0, 2, 6, 7, 3]), (1110, [5, 2, 0, 4, 6, 7]), (1100, [5, 3, 4, 0, 6, 7]), (1196, [4, 6, 1, 3, 5, 2]), (1185, [3, 4, 5, 7, 2, 1]), (86, [1, 4, 3, 2, 6, 7]), (86, [1, 5, 6, 7, 3, 2]), (1185, [5, 6, 2, 4, 1, 7]), (1196, [3, 5, 6, 1, 7, 4]), (1108, [4, 5, 6, 7, 2, 3])]
theorem tagsOK140_6 : checkFootprintTags B140 6 tags140_6 = true := by decide +kernel
theorem labelsOK140_6 : checkTagLabels models6 tags140_6 = true := by decide +kernel


theorem score140_0 : Erdos23Certificate89H8.block0 B140 = (-8924626075477432320000000000000) := by decide +kernel


theorem score140_1 : fastTagged1 B140 tags140_4 + 0 = (-4813405793809446056007557646720) := by decide +kernel


theorem score140_2 : Erdos23Certificate89H8.independentPairScore B140 + (tg3 B140 tags140_6 + 0) = (0) := by decide +kernel


theorem score140_3 : fastTagged4 B140 tags140_4 + 0 = (-584555708399455548711790000320) := by decide +kernel


theorem score140_4 : taggedBlock4 B140 tags140_6 = (0) := by decide +kernel


theorem score140_5 : Erdos23Certificate89H8.block5 B140 = (133122776617797120000000000000) := by decide +kernel


theorem score140_6 : taggedBlock6 B140 tags140_6 = (0) := by decide +kernel


theorem score140_7 : taggedBlock7 B140 tags140_6 = (0) := by decide +kernel


theorem score140_8 : fastTagged15 B140 tags140_4 + 0 = (1280791328729762155886129975040) := by decide +kernel


theorem score140_9 : taggedBlock9 B140 tags140_6 = (30970881913883855328000000000000) := by decide +kernel


theorem score140_10 : fastTagged21 B140 tags140_4 + 0 = (1374417209571201762866952433920) := by decide +kernel


theorem score140_11 : taggedBlock11 B140 tags140_6 = (5533197941609575237862015616000) := by decide +kernel


theorem score140_12 : taggedBlock12 B140 tags140_6 = (-12971754000180217784716530048000) := by decide +kernel


theorem score140_13 : memoGram29 B140 tags140_3 + 0 = (1230850015050072006301738118400) := by decide +kernel


theorem score140_14 : fusedGram30 B140 tags140_4 + 0 = (-274340398120468379821636542720) := by decide +kernel


theorem score140_15 : fastTagged31 B140 tags140_4 + 0 = (-3572635559618235938031293295360) := by decide +kernel


theorem score140_16 : taggedBlock16 B140 tags140_6 = (-4428517791143656126072781856000) := by decide +kernel


theorem score140_17 : memoGram37 B140 tags140_3 + 0 = (11273007963415437438933457785600) := by decide +kernel


theorem score140_18 : taggedBlock18 B140 tags140_6 = (12704611512912913440000000000000) := by decide +kernel


theorem score140_19 : fastTagged43 B140 tags140_4 + 0 = (181844803951413316073372517120) := by decide +kernel


theorem score140_20 : taggedBlock20 B140 tags140_6 = (-14386122987274684800000000000000) := by decide +kernel


theorem score140_21 : memoGram48 B140 tags140_3 + 0 = (1233842133610282682181886713600) := by decide +kernel


theorem score140_22 : quadFast49 B140 tags140_2 + 0 = (326731825334995196274674208000) := by decide +kernel


theorem score140_23 : taggedBlock23 B140 tags140_6 = (0) := by decide +kernel


theorem score140_24 : memoGram51 B140 tags140_2 + 0 = (-367736890877705138533420723200) := by decide +kernel


theorem score140_25 : Erdos23Certificate89H8.block25 B140 = (-10804306376869213824000000000000) := by decide +kernel


theorem score140_26 : taggedBlock26 B140 tags140_6 = (0) := by decide +kernel


theorem score140_27 : Erdos23Certificate89H8.compressedBlock27 B140 = (-5234039704335435840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked140 : score (Erdos23Enumeration.matrix 8 0x4110713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B140 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B140 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B140 x y = Erdos23Certificate89H8Core.B140 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B140 symmetric Erdos23Certificate89H8Core.tags140_2  Erdos23Certificate89H8Core.tags140_3  Erdos23Certificate89H8Core.tags140_4  Erdos23Certificate89H8Core.tags140_6
    Erdos23Certificate89H8Core.tagsOK140_2 Erdos23Certificate89H8Core.labelsOK140_2 Erdos23Certificate89H8Core.tagsOK140_3 Erdos23Certificate89H8Core.labelsOK140_3 Erdos23Certificate89H8Core.tagsOK140_4 Erdos23Certificate89H8Core.labelsOK140_4 Erdos23Certificate89H8Core.tagsOK140_6 Erdos23Certificate89H8Core.labelsOK140_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score140_0, Erdos23Certificate89H8Core.score140_1, Erdos23Certificate89H8Core.score140_2, Erdos23Certificate89H8Core.score140_3, Erdos23Certificate89H8Core.score140_4, Erdos23Certificate89H8Core.score140_5, Erdos23Certificate89H8Core.score140_6, Erdos23Certificate89H8Core.score140_7, Erdos23Certificate89H8Core.score140_8, Erdos23Certificate89H8Core.score140_9, Erdos23Certificate89H8Core.score140_10, Erdos23Certificate89H8Core.score140_11, Erdos23Certificate89H8Core.score140_12, Erdos23Certificate89H8Core.score140_13, Erdos23Certificate89H8Core.score140_14, Erdos23Certificate89H8Core.score140_15, Erdos23Certificate89H8Core.score140_16, Erdos23Certificate89H8Core.score140_17, Erdos23Certificate89H8Core.score140_18, Erdos23Certificate89H8Core.score140_19, Erdos23Certificate89H8Core.score140_20, Erdos23Certificate89H8Core.score140_21, Erdos23Certificate89H8Core.score140_22, Erdos23Certificate89H8Core.score140_23, Erdos23Certificate89H8Core.score140_24, Erdos23Certificate89H8Core.score140_25, Erdos23Certificate89H8Core.score140_26, Erdos23Certificate89H8Core.score140_27]
  decide +kernel

end Erdos23Certificate89H8
