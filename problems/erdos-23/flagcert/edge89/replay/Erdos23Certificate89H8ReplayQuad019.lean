import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B19 : Matrix 8 := fromRows 8 #[50, 65, 8, 4, 1, 1, 130, 64]

def tags19_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK19_2 : checkFootprintTags B19 2 tags19_2 = true := by decide +kernel
theorem labelsOK19_2 : checkTagLabels models2 tags19_2 = true := by decide +kernel

def tags19_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (1, [6, 7, 0]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (0, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (3, [6, 1, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (1, [6, 7, 3]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK19_3 : checkFootprintTags B19 3 tags19_3 = true := by decide +kernel
theorem labelsOK19_3 : checkTagLabels models3 tags19_3 = true := by decide +kernel

def tags19_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (3, [1, 0, 6, 2]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (3, [1, 0, 6, 3]), (1, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (13, [1, 6, 7, 0]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (3, [0, 4, 5, 2]), (1, [0, 4, 2, 6]), (1, [0, 4, 2, 7]), (1, [0, 5, 2, 6]), (1, [0, 5, 2, 7]), (1, [6, 7, 0, 2]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (1, [6, 7, 0, 3]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (12, [0, 6, 7, 4]), (12, [0, 6, 7, 5]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (12, [1, 2, 3, 6]), (1, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (0, [1, 2, 4, 7]), (1, [1, 6, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 7, 2]), (0, [1, 3, 4, 5]), (1, [1, 6, 3, 4]), (0, [1, 3, 4, 7]), (1, [1, 6, 3, 5]), (0, [1, 3, 5, 7]), (3, [6, 1, 7, 3]), (1, [1, 6, 4, 5]), (0, [1, 4, 5, 7]), (3, [6, 1, 7, 4]), (3, [6, 1, 7, 5]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (12, [2, 6, 7, 3]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (1, [6, 7, 2, 4]), (1, [6, 7, 2, 5]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (1, [6, 7, 3, 4]), (1, [6, 7, 3, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK19_4 : checkFootprintTags B19 4 tags19_4 = true := by decide +kernel
theorem labelsOK19_4 : checkTagLabels models4 tags19_4 = true := by decide +kernel

def tags19_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1185, [0, 1, 2, 3, 6, 4]), (76, [0, 2, 3, 1, 4, 7]), (1185, [0, 1, 2, 3, 6, 5]), (76, [0, 2, 3, 1, 5, 7]), (1185, [1, 6, 2, 3, 7, 0]), (77, [0, 1, 6, 4, 5, 2]), (11, [0, 1, 4, 5, 2, 7]), (86, [0, 6, 1, 7, 4, 2]), (86, [0, 6, 1, 7, 5, 2]), (77, [0, 1, 6, 4, 5, 3]), (11, [0, 1, 4, 5, 3, 7]), (86, [0, 6, 1, 7, 4, 3]), (86, [0, 6, 1, 7, 5, 3]), (1110, [0, 6, 1, 7, 4, 5]), (76, [0, 2, 3, 4, 5, 6]), (76, [0, 2, 3, 4, 5, 7]), (1184, [0, 2, 6, 7, 3, 4]), (1184, [0, 2, 6, 7, 3, 5]), (76, [0, 6, 7, 4, 5, 2]), (76, [0, 6, 7, 4, 5, 3]), (12, [1, 2, 3, 6, 4, 5]), (1, [2, 3, 1, 4, 5, 7]), (76, [6, 2, 3, 1, 7, 4]), (76, [6, 2, 3, 1, 7, 5]), (3, [6, 1, 7, 2, 4, 5]), (3, [6, 1, 7, 3, 4, 5]), (12, [2, 6, 7, 3, 4, 5])]
theorem tagsOK19_6 : checkFootprintTags B19 6 tags19_6 = true := by decide +kernel
theorem labelsOK19_6 : checkTagLabels models6 tags19_6 = true := by decide +kernel


theorem score19_0 : Erdos23Certificate89H8.block0 B19 = (29691544443415303680000000000000) := by decide +kernel


theorem score19_1 : fastTagged1 B19 tags19_4 + 0 = (26841061447881702818089762909440) := by decide +kernel


theorem score19_2 : Erdos23Certificate89H8.independentPairScore B19 + (tg3 B19 tags19_6 + 0) = (-9291761849702698711960063680000) := by decide +kernel


theorem score19_3 : fastTagged4 B19 tags19_4 + 0 = (-208657601895034666093912684800) := by decide +kernel


theorem score19_4 : taggedBlock4 B19 tags19_6 = (0) := by decide +kernel


theorem score19_5 : Erdos23Certificate89H8.block5 B19 = (846280508498853120000000000000) := by decide +kernel


theorem score19_6 : taggedBlock6 B19 tags19_6 = (-14105508217699158678308802912000) := by decide +kernel


theorem score19_7 : taggedBlock7 B19 tags19_6 = (0) := by decide +kernel


theorem score19_8 : fastTagged15 B19 tags19_4 + 0 = (0) := by decide +kernel


theorem score19_9 : taggedBlock9 B19 tags19_6 = (-1243770562844409600000000000000) := by decide +kernel


theorem score19_10 : fastTagged21 B19 tags19_4 + 0 = (8187062639821739102272579464960) := by decide +kernel


theorem score19_11 : taggedBlock11 B19 tags19_6 = (-26961754690640468160000000000000) := by decide +kernel


theorem score19_12 : taggedBlock12 B19 tags19_6 = (0) := by decide +kernel


theorem score19_13 : fastTagged29 B19 tags19_3 + 0 = (-1073071868464418998298669884800) := by decide +kernel


theorem score19_14 : fastTagged30 B19 tags19_4 + 0 = (-7747293933505140184295705099520) := by decide +kernel


theorem score19_15 : fastTagged31 B19 tags19_4 + 0 = (2664678832905908163679191432960) := by decide +kernel


theorem score19_16 : taggedBlock16 B19 tags19_6 = (32993241857787237119023835520000) := by decide +kernel


theorem score19_17 : fastTagged37 B19 tags19_3 + 0 = (-13479049394427481353245513433600) := by decide +kernel


theorem score19_18 : taggedBlock18 B19 tags19_6 = (7619752862518769280000000000000) := by decide +kernel


theorem score19_19 : fastTagged43 B19 tags19_4 + 0 = (-9807366433137984218253866883840) := by decide +kernel


theorem score19_20 : taggedBlock20 B19 tags19_6 = (-10413746376532773120000000000000) := by decide +kernel


theorem score19_21 : fastTagged48 B19 tags19_3 + 0 = (-2444137369408088725070365881600) := by decide +kernel


theorem score19_22 : quadFast49 B19 tags19_2 + 0 = (-3625307817734672171675318592000) := by decide +kernel


theorem score19_23 : taggedBlock23 B19 tags19_6 = (0) := by decide +kernel


theorem score19_24 : fastTagged51 B19 tags19_2 + 0 = (975184224803187752187328032000) := by decide +kernel


theorem score19_25 : Erdos23Certificate89H8.block25 B19 = (-20265317067422617344000000000000) := by decide +kernel


theorem score19_26 : taggedBlock26 B19 tags19_6 = (0) := by decide +kernel


theorem score19_27 : Erdos23Certificate89H8.compressedBlock27 B19 = (10715082420636095040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked19 : score (Erdos23Enumeration.matrix 8 0x8010461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B19 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B19 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B19 x y = Erdos23Certificate89H8Core.B19 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B19 symmetric Erdos23Certificate89H8Core.tags19_2  Erdos23Certificate89H8Core.tags19_3  Erdos23Certificate89H8Core.tags19_4  Erdos23Certificate89H8Core.tags19_6
    Erdos23Certificate89H8Core.tagsOK19_2 Erdos23Certificate89H8Core.labelsOK19_2 Erdos23Certificate89H8Core.tagsOK19_3 Erdos23Certificate89H8Core.labelsOK19_3 Erdos23Certificate89H8Core.tagsOK19_4 Erdos23Certificate89H8Core.labelsOK19_4 Erdos23Certificate89H8Core.tagsOK19_6 Erdos23Certificate89H8Core.labelsOK19_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score19_0, Erdos23Certificate89H8Core.score19_1, Erdos23Certificate89H8Core.score19_2, Erdos23Certificate89H8Core.score19_3, Erdos23Certificate89H8Core.score19_4, Erdos23Certificate89H8Core.score19_5, Erdos23Certificate89H8Core.score19_6, Erdos23Certificate89H8Core.score19_7, Erdos23Certificate89H8Core.score19_8, Erdos23Certificate89H8Core.score19_9, Erdos23Certificate89H8Core.score19_10, Erdos23Certificate89H8Core.score19_11, Erdos23Certificate89H8Core.score19_12, Erdos23Certificate89H8Core.score19_13, Erdos23Certificate89H8Core.score19_14, Erdos23Certificate89H8Core.score19_15, Erdos23Certificate89H8Core.score19_16, Erdos23Certificate89H8Core.score19_17, Erdos23Certificate89H8Core.score19_18, Erdos23Certificate89H8Core.score19_19, Erdos23Certificate89H8Core.score19_20, Erdos23Certificate89H8Core.score19_21, Erdos23Certificate89H8Core.score19_22, Erdos23Certificate89H8Core.score19_23, Erdos23Certificate89H8Core.score19_24, Erdos23Certificate89H8Core.score19_25, Erdos23Certificate89H8Core.score19_26, Erdos23Certificate89H8Core.score19_27]
  decide +kernel

end Erdos23Certificate89H8

