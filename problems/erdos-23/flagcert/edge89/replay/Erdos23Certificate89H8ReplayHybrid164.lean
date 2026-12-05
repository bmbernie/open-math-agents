import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B164 : Matrix 8 := fromRows 8 #[134, 105, 113, 146, 12, 6, 6, 9]

def tags164_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK164_2 : checkFootprintTags B164 2 tags164_2 = true := by decide +kernel
theorem labelsOK164_2 : checkTagLabels models2 tags164_2 = true := by decide +kernel

def tags164_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (3, [7, 0, 3]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [2, 6, 3]), (1, [3, 7, 2]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [3, 4, 7]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK164_3 : checkFootprintTags B164 3 tags164_3 = true := by decide +kernel
theorem labelsOK164_3 : checkTagLabels models3 tags164_3 = true := by decide +kernel

def tags164_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (30, [0, 3, 1, 7]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (3, [0, 1, 7, 4]), (11, [1, 0, 5, 6]), (13, [0, 1, 5, 7]), (13, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [2, 0, 6, 3]), (13, [0, 7, 3, 2]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (11, [2, 0, 5, 6]), (13, [0, 2, 5, 7]), (13, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (13, [3, 7, 0, 4]), (0, [0, 3, 5, 6]), (3, [7, 0, 3, 5]), (3, [7, 0, 3, 6]), (0, [0, 4, 5, 6]), (1, [0, 7, 4, 5]), (1, [0, 7, 4, 6]), (1, [0, 7, 5, 6]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [1, 6, 2, 3]), (3, [3, 1, 7, 2]), (13, [2, 5, 1, 4]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (30, [1, 2, 5, 6]), (3, [5, 1, 2, 7]), (3, [6, 1, 2, 7]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (11, [3, 1, 4, 7]), (11, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (13, [1, 3, 7, 6]), (3, [1, 5, 6, 4]), (1, [1, 5, 4, 7]), (1, [1, 6, 4, 7]), (3, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (13, [2, 4, 3, 6]), (13, [3, 4, 2, 7]), (3, [2, 5, 6, 3]), (12, [2, 3, 7, 5]), (12, [2, 3, 7, 6]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (3, [3, 4, 7, 5]), (3, [3, 4, 7, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK164_4 : checkFootprintTags B164 4 tags164_4 = true := by decide +kernel
theorem labelsOK164_4 : checkTagLabels models4 tags164_4 = true := by decide +kernel

def tags164_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [1, 2, 4, 3, 0, 6]), (3308, [0, 3, 4, 2, 1, 7]), (1246, [1, 2, 0, 5, 6, 3]), (3448, [0, 3, 5, 1, 2, 7]), (3448, [0, 3, 6, 1, 2, 7]), (1246, [2, 1, 0, 5, 6, 4]), (1197, [0, 2, 5, 1, 4, 7]), (1197, [0, 2, 6, 1, 4, 7]), (3302, [1, 2, 0, 7, 5, 6]), (1101, [1, 3, 4, 0, 5, 6]), (1197, [1, 3, 7, 0, 4, 5]), (1197, [1, 3, 7, 0, 4, 6]), (1118, [1, 7, 0, 3, 5, 6]), (77, [1, 0, 7, 5, 6, 4]), (1101, [2, 4, 3, 0, 5, 6]), (1260, [2, 3, 7, 0, 4, 5]), (1260, [2, 3, 7, 0, 4, 6]), (1110, [2, 7, 0, 3, 5, 6]), (1101, [2, 0, 7, 4, 5, 6]), (13, [3, 7, 0, 4, 5, 6]), (3308, [1, 2, 4, 3, 5, 6]), (1260, [3, 2, 5, 1, 4, 7]), (1260, [3, 2, 6, 1, 4, 7]), (3298, [1, 2, 3, 7, 5, 6]), (94, [2, 1, 5, 6, 4, 7]), (1109, [1, 3, 4, 7, 5, 6]), (1110, [2, 3, 4, 7, 5, 6])]
theorem tagsOK164_6 : checkFootprintTags B164 6 tags164_6 = true := by decide +kernel
theorem labelsOK164_6 : checkTagLabels models6 tags164_6 = true := by decide +kernel


theorem score164_0 : Erdos23Certificate89H8.block0 B164 = (-34668739754739256320000000000000) := by decide +kernel


theorem score164_1 : fastTagged1 B164 tags164_4 + 0 = (-6480775776870450371114426073600) := by decide +kernel


theorem score164_2 : Erdos23Certificate89H8.independentPairScore B164 + (tg3 B164 tags164_6 + 0) = (0) := by decide +kernel


theorem score164_3 : fastTagged4 B164 tags164_4 + 0 = (767567532525902372208105047040) := by decide +kernel


theorem score164_4 : taggedBlock4 B164 tags164_6 = (0) := by decide +kernel


theorem score164_5 : Erdos23Certificate89H8.block5 B164 = (234334434972274560000000000000) := by decide +kernel


theorem score164_6 : taggedBlock6 B164 tags164_6 = (-29687072994024998397082288128000) := by decide +kernel


theorem score164_7 : taggedBlock7 B164 tags164_6 = (0) := by decide +kernel


theorem score164_8 : fastTagged15 B164 tags164_4 + 0 = (28020838423733534250810546854400) := by decide +kernel


theorem score164_9 : taggedBlock9 B164 tags164_6 = (36943639549302800160000000000000) := by decide +kernel


theorem score164_10 : fastTagged21 B164 tags164_4 + 0 = (1070471514654109967090084870400) := by decide +kernel


theorem score164_11 : taggedBlock11 B164 tags164_6 = (-5374851197289347528025473664000) := by decide +kernel


theorem score164_12 : taggedBlock12 B164 tags164_6 = (18796930188821991360000000000000) := by decide +kernel


theorem score164_13 : memoGram29 B164 tags164_3 + 0 = (584801169296960985438198729600) := by decide +kernel


theorem score164_14 : fastTagged30 B164 tags164_4 + 0 = (7804368142791122252153909064960) := by decide +kernel


theorem score164_15 : fastTagged31 B164 tags164_4 + 0 = (-6338104482202169485607769062400) := by decide +kernel


theorem score164_16 : taggedBlock16 B164 tags164_6 = (0) := by decide +kernel


theorem score164_17 : memoGram37 B164 tags164_3 + 0 = (782306868598498341741630556800) := by decide +kernel


theorem score164_18 : taggedBlock18 B164 tags164_6 = (2409651388223291520000000000000) := by decide +kernel


theorem score164_19 : fastTagged43 B164 tags164_4 + 0 = (-3391896199582039657343744240640) := by decide +kernel


theorem score164_20 : taggedBlock20 B164 tags164_6 = (-416008676930616000000000000000) := by decide +kernel


theorem score164_21 : memoGram48 B164 tags164_3 + 0 = (4178582835750865119057545049600) := by decide +kernel


theorem score164_22 : quadFast49 B164 tags164_2 + 0 = (-1322746250051434710950078400000) := by decide +kernel


theorem score164_23 : taggedBlock23 B164 tags164_6 = (-437403408887047680000000000000) := by decide +kernel


theorem score164_24 : memoGram51 B164 tags164_2 + 0 = (-424681258398254158215982636800) := by decide +kernel


theorem score164_25 : Erdos23Certificate89H8.block25 B164 = (-7880340110787010944000000000000) := by decide +kernel


theorem score164_26 : taggedBlock26 B164 tags164_6 = (0) := by decide +kernel


theorem score164_27 : Erdos23Certificate89H8.compressedBlock27 B164 = (-5281153114990294080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked164 : score (Erdos23Enumeration.matrix 8 0x1231b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B164 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B164 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B164 x y = Erdos23Certificate89H8Core.B164 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B164 symmetric Erdos23Certificate89H8Core.tags164_2  Erdos23Certificate89H8Core.tags164_3  Erdos23Certificate89H8Core.tags164_4  Erdos23Certificate89H8Core.tags164_6
    Erdos23Certificate89H8Core.tagsOK164_2 Erdos23Certificate89H8Core.labelsOK164_2 Erdos23Certificate89H8Core.tagsOK164_3 Erdos23Certificate89H8Core.labelsOK164_3 Erdos23Certificate89H8Core.tagsOK164_4 Erdos23Certificate89H8Core.labelsOK164_4 Erdos23Certificate89H8Core.tagsOK164_6 Erdos23Certificate89H8Core.labelsOK164_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score164_0, Erdos23Certificate89H8Core.score164_1, Erdos23Certificate89H8Core.score164_2, Erdos23Certificate89H8Core.score164_3, Erdos23Certificate89H8Core.score164_4, Erdos23Certificate89H8Core.score164_5, Erdos23Certificate89H8Core.score164_6, Erdos23Certificate89H8Core.score164_7, Erdos23Certificate89H8Core.score164_8, Erdos23Certificate89H8Core.score164_9, Erdos23Certificate89H8Core.score164_10, Erdos23Certificate89H8Core.score164_11, Erdos23Certificate89H8Core.score164_12, Erdos23Certificate89H8Core.score164_13, Erdos23Certificate89H8Core.score164_14, Erdos23Certificate89H8Core.score164_15, Erdos23Certificate89H8Core.score164_16, Erdos23Certificate89H8Core.score164_17, Erdos23Certificate89H8Core.score164_18, Erdos23Certificate89H8Core.score164_19, Erdos23Certificate89H8Core.score164_20, Erdos23Certificate89H8Core.score164_21, Erdos23Certificate89H8Core.score164_22, Erdos23Certificate89H8Core.score164_23, Erdos23Certificate89H8Core.score164_24, Erdos23Certificate89H8Core.score164_25, Erdos23Certificate89H8Core.score164_26, Erdos23Certificate89H8Core.score164_27]
  decide +kernel

end Erdos23Certificate89H8

