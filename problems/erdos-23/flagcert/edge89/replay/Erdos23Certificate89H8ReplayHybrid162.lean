import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B162 : Matrix 8 := fromRows 8 #[6, 233, 241, 18, 12, 6, 6, 6]

def tags162_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK162_2 : checkFootprintTags B162 2 tags162_2 = true := by decide +kernel
theorem labelsOK162_2 : checkTagLabels models2 tags162_2 = true := by decide +kernel

def tags162_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (3, [6, 1, 2]), (3, [7, 1, 2]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (1, [1, 7, 4]), (3, [1, 5, 6]), (3, [1, 5, 7]), (3, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [2, 6, 3]), (1, [2, 7, 3]), (3, [2, 4, 5]), (3, [2, 4, 6]), (3, [2, 4, 7]), (3, [2, 5, 6]), (3, [2, 5, 7]), (3, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK162_3 : checkFootprintTags B162 3 tags162_3 = true := by decide +kernel
theorem labelsOK162_3 : checkTagLabels models3 tags162_3 = true := by decide +kernel

def tags162_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (30, [0, 7, 1, 2]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (3, [1, 0, 7, 4]), (11, [1, 0, 5, 6]), (11, [1, 0, 5, 7]), (11, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [2, 0, 6, 3]), (3, [2, 0, 7, 3]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (11, [2, 0, 5, 7]), (11, [2, 0, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [1, 6, 2, 3]), (13, [1, 7, 2, 3]), (13, [2, 5, 1, 4]), (13, [2, 6, 1, 4]), (13, [2, 7, 1, 4]), (30, [1, 2, 5, 6]), (30, [1, 2, 5, 7]), (30, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (13, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (11, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (3, [1, 5, 6, 4]), (3, [1, 5, 7, 4]), (3, [1, 6, 7, 4]), (11, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (13, [2, 4, 3, 6]), (13, [2, 4, 3, 7]), (3, [2, 5, 6, 3]), (3, [2, 5, 7, 3]), (3, [2, 6, 7, 3]), (11, [2, 4, 5, 6]), (11, [2, 4, 5, 7]), (11, [2, 4, 6, 7]), (11, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK162_4 : checkFootprintTags B162 4 tags162_4 = true := by decide +kernel
theorem labelsOK162_4 : checkTagLabels models4 tags162_4 = true := by decide +kernel

def tags162_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [1, 2, 4, 3, 0, 6]), (3308, [1, 2, 4, 3, 0, 7]), (1246, [1, 2, 0, 5, 6, 3]), (1246, [1, 2, 0, 5, 7, 3]), (1246, [1, 2, 0, 6, 7, 3]), (1246, [2, 1, 0, 5, 6, 4]), (1246, [2, 1, 0, 5, 7, 4]), (1246, [2, 1, 0, 6, 7, 4]), (3294, [1, 2, 0, 5, 6, 7]), (1101, [1, 3, 4, 0, 5, 6]), (1101, [1, 3, 4, 0, 5, 7]), (1101, [1, 3, 4, 0, 6, 7]), (1099, [1, 0, 3, 5, 6, 7]), (75, [1, 0, 5, 6, 7, 4]), (1101, [2, 4, 3, 0, 5, 6]), (1101, [2, 4, 3, 0, 5, 7]), (1101, [2, 4, 3, 0, 6, 7]), (75, [2, 0, 5, 6, 7, 3]), (1099, [2, 0, 4, 5, 6, 7]), (1, [3, 4, 0, 5, 6, 7]), (3308, [1, 2, 4, 3, 5, 6]), (3308, [1, 2, 4, 3, 5, 7]), (3308, [1, 2, 4, 3, 6, 7]), (1246, [1, 2, 5, 6, 7, 3]), (1246, [2, 1, 5, 6, 7, 4]), (1101, [1, 3, 4, 5, 6, 7]), (1101, [2, 4, 3, 5, 6, 7])]
theorem tagsOK162_6 : checkFootprintTags B162 6 tags162_6 = true := by decide +kernel
theorem labelsOK162_6 : checkTagLabels models6 tags162_6 = true := by decide +kernel


theorem score162_0 : Erdos23Certificate89H8.block0 B162 = (-34668739754739256320000000000000) := by decide +kernel


theorem score162_1 : fastTagged1 B162 tags162_4 + 0 = (0) := by decide +kernel


theorem score162_2 : Erdos23Certificate89H8.independentPairScore B162 + (tg3 B162 tags162_6 + 0) = (0) := by decide +kernel


theorem score162_3 : fastTagged4 B162 tags162_4 + 0 = (-2543081507691031342959943219200) := by decide +kernel


theorem score162_4 : taggedBlock4 B162 tags162_6 = (0) := by decide +kernel


theorem score162_5 : Erdos23Certificate89H8.block5 B162 = (1298670990708833280000000000000) := by decide +kernel


theorem score162_6 : taggedBlock6 B162 tags162_6 = (-8390608870156128000000000000000) := by decide +kernel


theorem score162_7 : taggedBlock7 B162 tags162_6 = (0) := by decide +kernel


theorem score162_8 : fastTagged15 B162 tags162_4 + 0 = (2059459821711596514614019517440) := by decide +kernel


theorem score162_9 : taggedBlock9 B162 tags162_6 = (0) := by decide +kernel


theorem score162_10 : fastTagged21 B162 tags162_4 + 0 = (13045293405525344606184929587200) := by decide +kernel


theorem score162_11 : taggedBlock11 B162 tags162_6 = (-28708912872269562240000000000000) := by decide +kernel


theorem score162_12 : taggedBlock12 B162 tags162_6 = (0) := by decide +kernel


theorem score162_13 : memoGram29 B162 tags162_3 + 0 = (-9814348368857334374092349683200) := by decide +kernel


theorem score162_14 : fastTagged30 B162 tags162_4 + 0 = (-17163461896635050812811174699520) := by decide +kernel


theorem score162_15 : fastTagged31 B162 tags162_4 + 0 = (-37933016372212972449066385443840) := by decide +kernel


theorem score162_16 : taggedBlock16 B162 tags162_6 = (0) := by decide +kernel


theorem score162_17 : memoGram37 B162 tags162_3 + 0 = (-29778800549028800644257708672000) := by decide +kernel


theorem score162_18 : taggedBlock18 B162 tags162_6 = (1345667009144451840000000000000) := by decide +kernel


theorem score162_19 : fastTagged43 B162 tags162_4 + 0 = (-12362714119034218291392616181760) := by decide +kernel


theorem score162_20 : taggedBlock20 B162 tags162_6 = (137726312495281171200000000000000) := by decide +kernel


theorem score162_21 : memoGram48 B162 tags162_3 + 0 = (4413277696371469080909055948800) := by decide +kernel


theorem score162_22 : quadFast49 B162 tags162_2 + 0 = (2354729248846680465968296704000) := by decide +kernel


theorem score162_23 : taggedBlock23 B162 tags162_6 = (0) := by decide +kernel


theorem score162_24 : memoGram51 B162 tags162_2 + 0 = (443243503507923043683335424000) := by decide +kernel


theorem score162_25 : Erdos23Certificate89H8.block25 B162 = (27501850856381400576000000000000) := by decide +kernel


theorem score162_26 : taggedBlock26 B162 tags162_6 = (-16941868992341758080000000000000) := by decide +kernel


theorem score162_27 : Erdos23Certificate89H8.compressedBlock27 B162 = (7998812338443696000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked162 : score (Erdos23Enumeration.matrix 8 0xc31b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B162 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B162 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B162 x y = Erdos23Certificate89H8Core.B162 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B162 symmetric Erdos23Certificate89H8Core.tags162_2  Erdos23Certificate89H8Core.tags162_3  Erdos23Certificate89H8Core.tags162_4  Erdos23Certificate89H8Core.tags162_6
    Erdos23Certificate89H8Core.tagsOK162_2 Erdos23Certificate89H8Core.labelsOK162_2 Erdos23Certificate89H8Core.tagsOK162_3 Erdos23Certificate89H8Core.labelsOK162_3 Erdos23Certificate89H8Core.tagsOK162_4 Erdos23Certificate89H8Core.labelsOK162_4 Erdos23Certificate89H8Core.tagsOK162_6 Erdos23Certificate89H8Core.labelsOK162_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score162_0, Erdos23Certificate89H8Core.score162_1, Erdos23Certificate89H8Core.score162_2, Erdos23Certificate89H8Core.score162_3, Erdos23Certificate89H8Core.score162_4, Erdos23Certificate89H8Core.score162_5, Erdos23Certificate89H8Core.score162_6, Erdos23Certificate89H8Core.score162_7, Erdos23Certificate89H8Core.score162_8, Erdos23Certificate89H8Core.score162_9, Erdos23Certificate89H8Core.score162_10, Erdos23Certificate89H8Core.score162_11, Erdos23Certificate89H8Core.score162_12, Erdos23Certificate89H8Core.score162_13, Erdos23Certificate89H8Core.score162_14, Erdos23Certificate89H8Core.score162_15, Erdos23Certificate89H8Core.score162_16, Erdos23Certificate89H8Core.score162_17, Erdos23Certificate89H8Core.score162_18, Erdos23Certificate89H8Core.score162_19, Erdos23Certificate89H8Core.score162_20, Erdos23Certificate89H8Core.score162_21, Erdos23Certificate89H8Core.score162_22, Erdos23Certificate89H8Core.score162_23, Erdos23Certificate89H8Core.score162_24, Erdos23Certificate89H8Core.score162_25, Erdos23Certificate89H8Core.score162_26, Erdos23Certificate89H8Core.score162_27]
  decide +kernel

end Erdos23Certificate89H8

