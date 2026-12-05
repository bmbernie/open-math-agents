import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B99 : Matrix 8 := fromRows 8 #[6, 73, 81, 162, 164, 24, 6, 24]

def tags99_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK99_2 : checkFootprintTags B99 2 tags99_2 = true := by decide +kernel
theorem labelsOK99_2 : checkTagLabels models2 tags99_2 = true := by decide +kernel

def tags99_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [3, 7, 0]), (1, [4, 5, 0]), (0, [0, 4, 6]), (1, [4, 7, 0]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (1, [4, 7, 1]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (1, [3, 7, 2]), (3, [4, 2, 5]), (3, [2, 4, 6]), (3, [4, 2, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (3, [7, 3, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (1, [3, 7, 6]), (1, [4, 5, 6]), (3, [4, 5, 7]), (1, [4, 7, 6]), (0, [5, 6, 7])]
theorem tagsOK99_3 : checkFootprintTags B99 3 tags99_3 = true := by decide +kernel
theorem labelsOK99_3 : checkTagLabels models3 tags99_3 = true := by decide +kernel

def tags99_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (12, [0, 4, 7, 1]), (3, [1, 0, 6, 5]), (1, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (12, [0, 3, 7, 2]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (13, [2, 4, 7, 0]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (3, [7, 3, 4, 0]), (1, [3, 5, 0, 6]), (3, [3, 5, 7, 0]), (1, [3, 7, 0, 6]), (1, [4, 5, 0, 6]), (3, [4, 5, 7, 0]), (1, [4, 7, 0, 6]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (3, [3, 1, 7, 2]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (3, [4, 2, 7, 1]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (13, [3, 7, 4, 1]), (13, [1, 3, 5, 6]), (11, [3, 1, 5, 7]), (13, [1, 3, 7, 6]), (12, [1, 4, 5, 6]), (3, [4, 5, 7, 1]), (12, [1, 4, 7, 6]), (1, [1, 6, 5, 7]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (13, [4, 7, 3, 2]), (12, [2, 3, 5, 6]), (3, [3, 5, 7, 2]), (12, [2, 3, 7, 6]), (13, [2, 4, 5, 6]), (11, [4, 2, 5, 7]), (13, [2, 4, 7, 6]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (30, [3, 4, 5, 7]), (3, [7, 3, 4, 6]), (3, [3, 5, 7, 6]), (3, [4, 5, 7, 6])]
theorem tagsOK99_4 : checkFootprintTags B99 4 tags99_4 = true := by decide +kernel
theorem labelsOK99_4 : checkTagLabels models4 tags99_4 = true := by decide +kernel

def tags99_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (3440, [0, 3, 4, 7, 2, 1]), (3298, [1, 2, 3, 5, 0, 6]), (1110, [3, 0, 1, 2, 5, 7]), (3298, [1, 2, 3, 7, 0, 6]), (3298, [2, 1, 4, 5, 0, 6]), (1110, [4, 0, 2, 1, 5, 7]), (3298, [2, 1, 4, 7, 0, 6]), (30, [0, 6, 1, 2, 5, 7]), (1110, [1, 5, 3, 4, 0, 6]), (3298, [3, 4, 1, 0, 5, 7]), (1110, [1, 7, 3, 4, 0, 6]), (1109, [1, 3, 5, 7, 0, 6]), (1108, [1, 4, 5, 7, 0, 6]), (1110, [2, 5, 4, 3, 0, 6]), (3298, [4, 3, 2, 0, 5, 7]), (1110, [2, 7, 4, 3, 0, 6]), (1108, [2, 3, 5, 7, 0, 6]), (1109, [2, 4, 5, 7, 0, 6]), (30, [3, 4, 5, 7, 0, 6]), (3440, [1, 2, 5, 4, 3, 6]), (1182, [3, 4, 5, 7, 2, 1]), (3440, [1, 2, 7, 4, 3, 6]), (1110, [3, 6, 1, 2, 5, 7]), (1110, [4, 6, 2, 1, 5, 7]), (3298, [3, 4, 1, 6, 5, 7]), (3298, [4, 3, 2, 6, 5, 7])]
theorem tagsOK99_6 : checkFootprintTags B99 6 tags99_6 = true := by decide +kernel
theorem labelsOK99_6 : checkTagLabels models6 tags99_6 = true := by decide +kernel


theorem score99_0 : Erdos23Certificate89H8.block0 B99 = (-21796682915108344320000000000000) := by decide +kernel


theorem score99_1 : fastTagged1 B99 tags99_4 + 0 = (-31105309307736356470891695859200) := by decide +kernel


theorem score99_2 : Erdos23Certificate89H8.independentPairScore B99 + (tg3 B99 tags99_6 + 0) = (0) := by decide +kernel


theorem score99_3 : fastTagged4 B99 tags99_4 + 0 = (630211402970269097825448733440) := by decide +kernel


theorem score99_4 : taggedBlock4 B99 tags99_6 = (0) := by decide +kernel


theorem score99_5 : Erdos23Certificate89H8.block5 B99 = (19017539516828160000000000000) := by decide +kernel


theorem score99_6 : taggedBlock6 B99 tags99_6 = (0) := by decide +kernel


theorem score99_7 : taggedBlock7 B99 tags99_6 = (-60087967769197070741350287360000) := by decide +kernel


theorem score99_8 : fastTagged15 B99 tags99_4 + 0 = (-29396178042000989055847423902720) := by decide +kernel


theorem score99_9 : taggedBlock9 B99 tags99_6 = (64527333326132624640000000000000) := by decide +kernel


theorem score99_10 : fastTagged21 B99 tags99_4 + 0 = (9924097914534921218498123274240) := by decide +kernel


theorem score99_11 : taggedBlock11 B99 tags99_6 = (145523873234941761555754311168000) := by decide +kernel


theorem score99_12 : taggedBlock12 B99 tags99_6 = (0) := by decide +kernel


theorem score99_13 : fastTagged29 B99 tags99_3 + 0 = (-251130668600914864853857920000) := by decide +kernel


theorem score99_14 : fastTagged30 B99 tags99_4 + 0 = (14880253024078750760507903232000) := by decide +kernel


theorem score99_15 : fastTagged31 B99 tags99_4 + 0 = (-13476040930070326263752389708800) := by decide +kernel


theorem score99_16 : taggedBlock16 B99 tags99_6 = (-2864017972790472960000000000000) := by decide +kernel


theorem score99_17 : fastTagged37 B99 tags99_3 + 0 = (-13039247757823033645405725926400) := by decide +kernel


theorem score99_18 : taggedBlock18 B99 tags99_6 = (-18633432175475927040000000000000) := by decide +kernel


theorem score99_19 : fastTagged43 B99 tags99_4 + 0 = (-22559104149055815177737944243200) := by decide +kernel


theorem score99_20 : taggedBlock20 B99 tags99_6 = (0) := by decide +kernel


theorem score99_21 : fastTagged48 B99 tags99_3 + 0 = (1987896309354133331022242419200) := by decide +kernel


theorem score99_22 : quadFast49 B99 tags99_2 + 0 = (-9654469571539405550004439680000) := by decide +kernel


theorem score99_23 : taggedBlock23 B99 tags99_6 = (0) := by decide +kernel


theorem score99_24 : fastTagged51 B99 tags99_2 + 0 = (-136142248080721880480224896000) := by decide +kernel


theorem score99_25 : Erdos23Certificate89H8.block25 B99 = (-14872232427924275712000000000000) := by decide +kernel


theorem score99_26 : taggedBlock26 B99 tags99_6 = (0) := by decide +kernel


theorem score99_27 : Erdos23Certificate89H8.compressedBlock27 B99 = (324315571019489280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked99 : score (Erdos23Enumeration.matrix 8 0x3036113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B99 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B99 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B99 x y = Erdos23Certificate89H8Core.B99 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B99 symmetric Erdos23Certificate89H8Core.tags99_2  Erdos23Certificate89H8Core.tags99_3  Erdos23Certificate89H8Core.tags99_4  Erdos23Certificate89H8Core.tags99_6
    Erdos23Certificate89H8Core.tagsOK99_2 Erdos23Certificate89H8Core.labelsOK99_2 Erdos23Certificate89H8Core.tagsOK99_3 Erdos23Certificate89H8Core.labelsOK99_3 Erdos23Certificate89H8Core.tagsOK99_4 Erdos23Certificate89H8Core.labelsOK99_4 Erdos23Certificate89H8Core.tagsOK99_6 Erdos23Certificate89H8Core.labelsOK99_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score99_0, Erdos23Certificate89H8Core.score99_1, Erdos23Certificate89H8Core.score99_2, Erdos23Certificate89H8Core.score99_3, Erdos23Certificate89H8Core.score99_4, Erdos23Certificate89H8Core.score99_5, Erdos23Certificate89H8Core.score99_6, Erdos23Certificate89H8Core.score99_7, Erdos23Certificate89H8Core.score99_8, Erdos23Certificate89H8Core.score99_9, Erdos23Certificate89H8Core.score99_10, Erdos23Certificate89H8Core.score99_11, Erdos23Certificate89H8Core.score99_12, Erdos23Certificate89H8Core.score99_13, Erdos23Certificate89H8Core.score99_14, Erdos23Certificate89H8Core.score99_15, Erdos23Certificate89H8Core.score99_16, Erdos23Certificate89H8Core.score99_17, Erdos23Certificate89H8Core.score99_18, Erdos23Certificate89H8Core.score99_19, Erdos23Certificate89H8Core.score99_20, Erdos23Certificate89H8Core.score99_21, Erdos23Certificate89H8Core.score99_22, Erdos23Certificate89H8Core.score99_23, Erdos23Certificate89H8Core.score99_24, Erdos23Certificate89H8Core.score99_25, Erdos23Certificate89H8Core.score99_26, Erdos23Certificate89H8Core.score99_27]
  decide +kernel

end Erdos23Certificate89H8

