import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B141 : Matrix 8 := fromRows 8 #[38, 201, 17, 18, 12, 193, 34, 34]

def tags141_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK141_2 : checkFootprintTags B141 2 tags141_2 = true := by decide +kernel
theorem labelsOK141_2 : checkTagLabels models2 tags141_2 = true := by decide +kernel

def tags141_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (3, [5, 0, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [1, 7, 2]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [1, 7, 4]), (3, [6, 1, 5]), (3, [7, 1, 5]), (3, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [5, 7, 4]), (0, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK141_3 : checkFootprintTags B141 3 tags141_3 = true := by decide +kernel
theorem labelsOK141_3 : checkTagLabels models3 tags141_3 = true := by decide +kernel

def tags141_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (13, [0, 1, 7, 2]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (3, [1, 0, 7, 4]), (30, [0, 6, 1, 5]), (30, [0, 7, 1, 5]), (11, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (13, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (3, [5, 0, 6, 3]), (3, [5, 0, 7, 3]), (0, [0, 3, 6, 7]), (3, [5, 0, 6, 4]), (3, [5, 0, 7, 4]), (0, [0, 4, 6, 7]), (11, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (3, [1, 3, 7, 2]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (12, [1, 2, 4, 7]), (3, [6, 1, 5, 2]), (3, [7, 1, 5, 2]), (3, [1, 6, 7, 2]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (13, [1, 3, 4, 7]), (13, [1, 6, 5, 3]), (13, [1, 7, 5, 3]), (11, [1, 3, 6, 7]), (3, [6, 1, 5, 4]), (3, [7, 1, 5, 4]), (3, [1, 6, 7, 4]), (30, [1, 5, 6, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (1, [5, 7, 2, 3]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (12, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (3, [5, 6, 7, 2]), (12, [3, 5, 6, 4]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (3, [5, 6, 7, 3]), (3, [5, 6, 7, 4])]
theorem tagsOK141_4 : checkFootprintTags B141 4 tags141_4 = true := by decide +kernel
theorem labelsOK141_4 : checkTagLabels models4 tags141_4 = true := by decide +kernel

def tags141_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (1260, [1, 2, 4, 3, 0, 7]), (1197, [0, 1, 6, 5, 3, 2]), (1197, [0, 1, 7, 5, 3, 2]), (1101, [1, 0, 2, 3, 6, 7]), (3298, [0, 6, 2, 4, 1, 5]), (3298, [0, 7, 2, 4, 1, 5]), (1110, [1, 2, 0, 4, 6, 7]), (3302, [1, 5, 0, 2, 6, 7]), (3298, [1, 5, 3, 4, 0, 6]), (3298, [1, 5, 3, 4, 0, 7]), (1101, [1, 3, 4, 0, 6, 7]), (1246, [1, 5, 0, 6, 7, 3]), (222, [1, 5, 0, 6, 7, 4]), (1196, [4, 5, 0, 2, 6, 3]), (1196, [4, 5, 0, 2, 7, 3]), (13, [2, 4, 3, 0, 6, 7]), (77, [5, 0, 2, 6, 7, 3]), (1110, [5, 2, 0, 4, 6, 7]), (1100, [5, 3, 4, 0, 6, 7]), (1196, [4, 6, 1, 3, 5, 2]), (1196, [4, 7, 1, 3, 5, 2]), (1110, [1, 4, 3, 2, 6, 7]), (94, [1, 5, 6, 7, 3, 2]), (3296, [1, 5, 2, 4, 6, 7]), (3298, [1, 5, 3, 4, 6, 7]), (1108, [4, 5, 6, 7, 2, 3])]
theorem tagsOK141_6 : checkFootprintTags B141 6 tags141_6 = true := by decide +kernel
theorem labelsOK141_6 : checkTagLabels models6 tags141_6 = true := by decide +kernel


theorem score141_0 : Erdos23Certificate89H8.block0 B141 = (-21796682915108344320000000000000) := by decide +kernel


theorem score141_1 : fastTagged1 B141 tags141_4 + 0 = (-8538680372530131326211454912320) := by decide +kernel


theorem score141_2 : Erdos23Certificate89H8.independentPairScore B141 + (tg3 B141 tags141_6 + 0) = (0) := by decide +kernel


theorem score141_3 : fastTagged4 B141 tags141_4 + 0 = (153590810927351930280825156480) := by decide +kernel


theorem score141_4 : taggedBlock4 B141 tags141_6 = (-9650780640179126247604387968000) := by decide +kernel


theorem score141_5 : Erdos23Certificate89H8.block5 B141 = (48913424683200000000000000000) := by decide +kernel


theorem score141_6 : taggedBlock6 B141 tags141_6 = (1994885004737224104800270976000) := by decide +kernel


theorem score141_7 : taggedBlock7 B141 tags141_6 = (0) := by decide +kernel


theorem score141_8 : fastTagged15 B141 tags141_4 + 0 = (4921530661247786514477099936000) := by decide +kernel


theorem score141_9 : taggedBlock9 B141 tags141_6 = (-11910790652386792320000000000000) := by decide +kernel


theorem score141_10 : fastTagged21 B141 tags141_4 + 0 = (5142770243901468804084896828160) := by decide +kernel


theorem score141_11 : taggedBlock11 B141 tags141_6 = (-9147021593607482760801831744000) := by decide +kernel


theorem score141_12 : taggedBlock12 B141 tags141_6 = (21591549512661603638818049472000) := by decide +kernel


theorem score141_13 : memoGram29 B141 tags141_3 + 0 = (3377760331767678258014149891200) := by decide +kernel


theorem score141_14 : fastTagged30 B141 tags141_4 + 0 = (85347357482199480903536716800) := by decide +kernel


theorem score141_15 : fastTagged31 B141 tags141_4 + 0 = (-5555804428402941274325228572800) := by decide +kernel


theorem score141_16 : taggedBlock16 B141 tags141_6 = (-3541956720147173170394576640000) := by decide +kernel


theorem score141_17 : memoGram37 B141 tags141_3 + 0 = (25095388876778667166583133916800) := by decide +kernel


theorem score141_18 : taggedBlock18 B141 tags141_6 = (29940445296258235200000000000000) := by decide +kernel


theorem score141_19 : fastTagged43 B141 tags141_4 + 0 = (5644170366284801754926784011520) := by decide +kernel


theorem score141_20 : taggedBlock20 B141 tags141_6 = (-11061927515064666240000000000000) := by decide +kernel


theorem score141_21 : memoGram48 B141 tags141_3 + 0 = (3574024406707353305622672556800) := by decide +kernel


theorem score141_22 : quadFast49 B141 tags141_2 + 0 = (-165991942516958122833176832000) := by decide +kernel


theorem score141_23 : taggedBlock23 B141 tags141_6 = (0) := by decide +kernel


theorem score141_24 : memoGram51 B141 tags141_2 + 0 = (-1795026711103675640419029062400) := by decide +kernel


theorem score141_25 : Erdos23Certificate89H8.block25 B141 = (-12385203914926136448000000000000) := by decide +kernel


theorem score141_26 : taggedBlock26 B141 tags141_6 = (0) := by decide +kernel


theorem score141_27 : Erdos23Certificate89H8.compressedBlock27 B141 = (-6117690069292253760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked141 : score (Erdos23Enumeration.matrix 8 0x4510713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B141 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B141 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B141 x y = Erdos23Certificate89H8Core.B141 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B141 symmetric Erdos23Certificate89H8Core.tags141_2  Erdos23Certificate89H8Core.tags141_3  Erdos23Certificate89H8Core.tags141_4  Erdos23Certificate89H8Core.tags141_6
    Erdos23Certificate89H8Core.tagsOK141_2 Erdos23Certificate89H8Core.labelsOK141_2 Erdos23Certificate89H8Core.tagsOK141_3 Erdos23Certificate89H8Core.labelsOK141_3 Erdos23Certificate89H8Core.tagsOK141_4 Erdos23Certificate89H8Core.labelsOK141_4 Erdos23Certificate89H8Core.tagsOK141_6 Erdos23Certificate89H8Core.labelsOK141_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score141_0, Erdos23Certificate89H8Core.score141_1, Erdos23Certificate89H8Core.score141_2, Erdos23Certificate89H8Core.score141_3, Erdos23Certificate89H8Core.score141_4, Erdos23Certificate89H8Core.score141_5, Erdos23Certificate89H8Core.score141_6, Erdos23Certificate89H8Core.score141_7, Erdos23Certificate89H8Core.score141_8, Erdos23Certificate89H8Core.score141_9, Erdos23Certificate89H8Core.score141_10, Erdos23Certificate89H8Core.score141_11, Erdos23Certificate89H8Core.score141_12, Erdos23Certificate89H8Core.score141_13, Erdos23Certificate89H8Core.score141_14, Erdos23Certificate89H8Core.score141_15, Erdos23Certificate89H8Core.score141_16, Erdos23Certificate89H8Core.score141_17, Erdos23Certificate89H8Core.score141_18, Erdos23Certificate89H8Core.score141_19, Erdos23Certificate89H8Core.score141_20, Erdos23Certificate89H8Core.score141_21, Erdos23Certificate89H8Core.score141_22, Erdos23Certificate89H8Core.score141_23, Erdos23Certificate89H8Core.score141_24, Erdos23Certificate89H8Core.score141_25, Erdos23Certificate89H8Core.score141_26, Erdos23Certificate89H8Core.score141_27]
  decide +kernel

end Erdos23Certificate89H8
