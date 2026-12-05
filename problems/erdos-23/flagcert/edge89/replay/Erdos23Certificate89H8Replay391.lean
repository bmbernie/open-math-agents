import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B391 : Matrix 8 := fromRows 8 #[38, 89, 89, 38, 38, 25, 6, 0]

def tags391_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK391_2 : checkFootprintTags B391 2 tags391_2 = true := by decide +kernel
theorem labelsOK391_2 : checkTagLabels models2 tags391_2 = true := by decide +kernel

def tags391_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [5, 0, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK391_3 : checkFootprintTags B391 3 tags391_3 = true := by decide +kernel
theorem labelsOK391_3 : checkTagLabels models3 tags391_3 = true := by decide +kernel

def tags391_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 6, 5]), (3, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 4, 6]), (3, [5, 0, 4, 7]), (0, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (3, [3, 1, 5, 7]), (3, [1, 3, 6, 7]), (13, [1, 4, 5, 6]), (3, [4, 1, 5, 7]), (3, [1, 4, 6, 7]), (1, [1, 6, 5, 7]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (13, [2, 3, 5, 6]), (3, [3, 2, 5, 7]), (3, [2, 3, 6, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK391_4 : checkFootprintTags B391 4 tags391_4 = true := by decide +kernel
theorem labelsOK391_4 : checkTagLabels models4 tags391_4 = true := by decide +kernel

def tags391_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 6, 1, 2, 5]), (222, [0, 3, 1, 2, 5, 7]), (222, [1, 2, 0, 3, 6, 7]), (3576, [0, 4, 6, 1, 2, 5]), (222, [0, 4, 1, 2, 5, 7]), (222, [1, 2, 0, 4, 6, 7]), (94, [0, 6, 1, 2, 5, 7]), (1246, [1, 5, 0, 3, 4, 6]), (222, [1, 5, 0, 3, 4, 7]), (75, [1, 0, 3, 4, 6, 7]), (94, [1, 5, 0, 3, 6, 7]), (94, [1, 5, 0, 4, 6, 7]), (1246, [2, 5, 0, 3, 4, 6]), (222, [2, 5, 0, 3, 4, 7]), (75, [2, 0, 3, 4, 6, 7]), (94, [2, 5, 0, 3, 6, 7]), (94, [2, 5, 0, 4, 6, 7]), (11, [5, 0, 3, 4, 6, 7]), (3576, [1, 2, 5, 3, 4, 6]), (222, [3, 4, 1, 2, 5, 7]), (222, [1, 2, 3, 4, 6, 7]), (94, [3, 6, 1, 2, 5, 7]), (94, [4, 6, 1, 2, 5, 7]), (94, [1, 5, 3, 4, 6, 7]), (94, [2, 5, 3, 4, 6, 7])]
theorem tagsOK391_6 : checkFootprintTags B391 6 tags391_6 = true := by decide +kernel
theorem labelsOK391_6 : checkTagLabels models6 tags391_6 = true := by decide +kernel


theorem score391_0 : Erdos23Certificate89H8.block0 B391 = (-34668739754739256320000000000000) := by decide +kernel


theorem score391_1 : fastTagged1 B391 tags391_4 + 0 = (0) := by decide +kernel


theorem score391_2 : Erdos23Certificate89H8.independentPairScore B391 + (tg3 B391 tags391_6 + 0) = (0) := by decide +kernel


theorem score391_3 : fastTagged4 B391 tags391_4 + 0 = (-2011431100502873497078293949440) := by decide +kernel


theorem score391_4 : taggedBlock4 B391 tags391_6 = (-32148109900368049982062173120000) := by decide +kernel


theorem score391_5 : Erdos23Certificate89H8.block5 B391 = (-5175412073510152320000000000000) := by decide +kernel


theorem score391_6 : taggedBlock6 B391 tags391_6 = (-3404291836511725340731881408000) := by decide +kernel


theorem score391_7 : taggedBlock7 B391 tags391_6 = (0) := by decide +kernel


theorem score391_8 : fastTagged15 B391 tags391_4 + 0 = (-6409070754639349509846191520000) := by decide +kernel


theorem score391_9 : taggedBlock9 B391 tags391_6 = (0) := by decide +kernel


theorem score391_10 : fastTagged21 B391 tags391_4 + 0 = (-22604983817367325561581946083840) := by decide +kernel


theorem score391_11 : taggedBlock11 B391 tags391_6 = (-418855438247178240000000000000) := by decide +kernel


theorem score391_12 : taggedBlock12 B391 tags391_6 = (0) := by decide +kernel


theorem score391_13 : fastTagged29 B391 tags391_3 + 0 = (433076565925543900125152217600) := by decide +kernel


theorem score391_14 : fastTagged30 B391 tags391_4 + 0 = (27690735931456838182805097607680) := by decide +kernel


theorem score391_15 : fastTagged31 B391 tags391_4 + 0 = (-5019396432051504946593310110720) := by decide +kernel


theorem score391_16 : taggedBlock16 B391 tags391_6 = (0) := by decide +kernel


theorem score391_17 : fastTagged37 B391 tags391_3 + 0 = (-27676672834787559429199183353600) := by decide +kernel


theorem score391_18 : taggedBlock18 B391 tags391_6 = (17327831773497085705460948352000) := by decide +kernel


theorem score391_19 : fastTagged43 B391 tags391_4 + 0 = (8003343800937372235674880055040) := by decide +kernel


theorem score391_20 : taggedBlock20 B391 tags391_6 = (36649733454408856320000000000000) := by decide +kernel


theorem score391_21 : fastTagged48 B391 tags391_3 + 0 = (-6498334813997477544576804921600) := by decide +kernel


theorem score391_22 : fastTagged49 B391 tags391_2 + 0 = (-8582643749193940625841556992000) := by decide +kernel


theorem score391_23 : taggedBlock23 B391 tags391_6 = (0) := by decide +kernel


theorem score391_24 : fastTagged51 B391 tags391_2 + 0 = (1046635899196783148708047084800) := by decide +kernel


theorem score391_25 : Erdos23Certificate89H8.block25 B391 = (-46968873441456371328000000000000) := by decide +kernel


theorem score391_26 : taggedBlock26 B391 tags391_6 = (0) := by decide +kernel


theorem score391_27 : Erdos23Certificate89H8.compressedBlock27 B391 = (-521583412766834880000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked391 : score (Erdos23Enumeration.matrix 8 0x365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B391 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B391 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B391 x y = Erdos23Certificate89H8Core.B391 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B391 symmetric Erdos23Certificate89H8Core.tags391_2  Erdos23Certificate89H8Core.tags391_3  Erdos23Certificate89H8Core.tags391_4  Erdos23Certificate89H8Core.tags391_6
    Erdos23Certificate89H8Core.tagsOK391_2 Erdos23Certificate89H8Core.labelsOK391_2 Erdos23Certificate89H8Core.tagsOK391_3 Erdos23Certificate89H8Core.labelsOK391_3 Erdos23Certificate89H8Core.tagsOK391_4 Erdos23Certificate89H8Core.labelsOK391_4 Erdos23Certificate89H8Core.tagsOK391_6 Erdos23Certificate89H8Core.labelsOK391_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score391_0, Erdos23Certificate89H8Core.score391_1, Erdos23Certificate89H8Core.score391_2, Erdos23Certificate89H8Core.score391_3, Erdos23Certificate89H8Core.score391_4, Erdos23Certificate89H8Core.score391_5, Erdos23Certificate89H8Core.score391_6, Erdos23Certificate89H8Core.score391_7, Erdos23Certificate89H8Core.score391_8, Erdos23Certificate89H8Core.score391_9, Erdos23Certificate89H8Core.score391_10, Erdos23Certificate89H8Core.score391_11, Erdos23Certificate89H8Core.score391_12, Erdos23Certificate89H8Core.score391_13, Erdos23Certificate89H8Core.score391_14, Erdos23Certificate89H8Core.score391_15, Erdos23Certificate89H8Core.score391_16, Erdos23Certificate89H8Core.score391_17, Erdos23Certificate89H8Core.score391_18, Erdos23Certificate89H8Core.score391_19, Erdos23Certificate89H8Core.score391_20, Erdos23Certificate89H8Core.score391_21, Erdos23Certificate89H8Core.score391_22, Erdos23Certificate89H8Core.score391_23, Erdos23Certificate89H8Core.score391_24, Erdos23Certificate89H8Core.score391_25, Erdos23Certificate89H8Core.score391_26, Erdos23Certificate89H8Core.score391_27]
  decide +kernel

end Erdos23Certificate89H8
