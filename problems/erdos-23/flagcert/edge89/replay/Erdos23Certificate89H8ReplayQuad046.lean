import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B46 : Matrix 8 := fromRows 8 #[30, 33, 65, 1, 1, 2, 4, 0]

def tags46_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK46_2 : checkFootprintTags B46 2 tags46_2 = true := by decide +kernel
theorem labelsOK46_2 : checkTagLabels models2 tags46_2 = true := by decide +kernel

def tags46_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (1, [2, 6, 3]), (0, [2, 3, 7]), (0, [2, 4, 5]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK46_3 : checkFootprintTags B46 3 tags46_3 = true := by decide +kernel
theorem labelsOK46_3 : checkTagLabels models3 tags46_3 = true := by decide +kernel

def tags46_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (13, [0, 2, 6, 3]), (3, [0, 2, 3, 7]), (3, [0, 2, 4, 5]), (13, [0, 2, 6, 4]), (3, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (1, [2, 6, 1, 3]), (0, [1, 2, 3, 7]), (1, [1, 5, 2, 4]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (1, [2, 6, 1, 7]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (1, [1, 5, 3, 6]), (1, [1, 5, 3, 7]), (0, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (1, [2, 6, 3, 4]), (0, [2, 3, 4, 7]), (1, [2, 6, 3, 5]), (0, [2, 3, 5, 7]), (1, [2, 6, 3, 7]), (1, [2, 6, 4, 5]), (0, [2, 4, 5, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK46_4 : checkFootprintTags B46 4 tags46_4 = true := by decide +kernel
theorem labelsOK46_4 : checkTagLabels models4 tags46_4 = true := by decide +kernel

def tags46_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (75, [0, 1, 2, 3, 4, 7]), (1187, [0, 1, 2, 6, 5, 3]), (77, [0, 1, 5, 2, 3, 7]), (77, [0, 2, 6, 1, 3, 7]), (1187, [0, 1, 2, 6, 5, 4]), (77, [0, 1, 5, 2, 4, 7]), (77, [0, 2, 6, 1, 4, 7]), (86, [1, 2, 0, 6, 5, 7]), (77, [0, 1, 5, 3, 4, 6]), (77, [0, 1, 5, 3, 4, 7]), (11, [0, 1, 3, 4, 6, 7]), (13, [0, 1, 5, 3, 6, 7]), (13, [0, 1, 5, 4, 6, 7]), (77, [0, 2, 6, 3, 4, 5]), (11, [0, 2, 3, 4, 5, 7]), (77, [0, 2, 6, 3, 4, 7]), (13, [0, 2, 6, 3, 5, 7]), (13, [0, 2, 6, 4, 5, 7]), (3, [0, 3, 4, 5, 6, 7]), (12, [1, 2, 6, 5, 3, 4]), (1, [1, 5, 2, 3, 4, 7]), (1, [2, 6, 1, 3, 4, 7]), (12, [1, 2, 6, 5, 3, 7]), (12, [1, 2, 6, 5, 4, 7]), (1, [1, 5, 3, 4, 6, 7]), (1, [2, 6, 3, 4, 5, 7])]
theorem tagsOK46_6 : checkFootprintTags B46 6 tags46_6 = true := by decide +kernel
theorem labelsOK46_6 : checkTagLabels models6 tags46_6 = true := by decide +kernel


theorem score46_0 : Erdos23Certificate89H8.block0 B46 = (29691544443415303680000000000000) := by decide +kernel


theorem score46_1 : fastTagged1 B46 tags46_4 + 0 = (-2984312358844423579903330350720) := by decide +kernel


theorem score46_2 : Erdos23Certificate89H8.independentPairScore B46 + (tg3 B46 tags46_6 + 0) = (0) := by decide +kernel


theorem score46_3 : fastTagged4 B46 tags46_4 + 0 = (3981759437498716939148911766400) := by decide +kernel


theorem score46_4 : taggedBlock4 B46 tags46_6 = (0) := by decide +kernel


theorem score46_5 : Erdos23Certificate89H8.block5 B46 = (-1112526061734447360000000000000) := by decide +kernel


theorem score46_6 : taggedBlock6 B46 tags46_6 = (-19090220236118065816606595232000) := by decide +kernel


theorem score46_7 : taggedBlock7 B46 tags46_6 = (0) := by decide +kernel


theorem score46_8 : fastTagged15 B46 tags46_4 + 0 = (0) := by decide +kernel


theorem score46_9 : taggedBlock9 B46 tags46_6 = (-8616588892192512000000000000000) := by decide +kernel


theorem score46_10 : fastTagged21 B46 tags46_4 + 0 = (19031248011918775535429343505920) := by decide +kernel


theorem score46_11 : taggedBlock11 B46 tags46_6 = (-21608620579886376960000000000000) := by decide +kernel


theorem score46_12 : taggedBlock12 B46 tags46_6 = (0) := by decide +kernel


theorem score46_13 : fastTagged29 B46 tags46_3 + 0 = (3121721696327802407407951891200) := by decide +kernel


theorem score46_14 : fastTagged30 B46 tags46_4 + 0 = (3399679922014343176918536199680) := by decide +kernel


theorem score46_15 : fastTagged31 B46 tags46_4 + 0 = (-3458952006465221901991194854400) := by decide +kernel


theorem score46_16 : taggedBlock16 B46 tags46_6 = (0) := by decide +kernel


theorem score46_17 : fastTagged37 B46 tags46_3 + 0 = (4085430316135427065709544364800) := by decide +kernel


theorem score46_18 : taggedBlock18 B46 tags46_6 = (-3178746512572055040000000000000) := by decide +kernel


theorem score46_19 : fastTagged43 B46 tags46_4 + 0 = (7142108324153201172824860212480) := by decide +kernel


theorem score46_20 : taggedBlock20 B46 tags46_6 = (-26657483841056154240000000000000) := by decide +kernel


theorem score46_21 : fastTagged48 B46 tags46_3 + 0 = (-364445535135489292178771616000) := by decide +kernel


theorem score46_22 : quadFast49 B46 tags46_2 + 0 = (-4063289458758909863076175968000) := by decide +kernel


theorem score46_23 : taggedBlock23 B46 tags46_6 = (0) := by decide +kernel


theorem score46_24 : fastTagged51 B46 tags46_2 + 0 = (431459810599306235975203852800) := by decide +kernel


theorem score46_25 : Erdos23Certificate89H8.block25 B46 = (19265201881758112896000000000000) := by decide +kernel


theorem score46_26 : taggedBlock26 B46 tags46_6 = (0) := by decide +kernel


theorem score46_27 : Erdos23Certificate89H8.compressedBlock27 B46 = (835040203506653760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked46 : score (Erdos23Enumeration.matrix 8 0x2084b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B46 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B46 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B46 x y = Erdos23Certificate89H8Core.B46 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B46 symmetric Erdos23Certificate89H8Core.tags46_2  Erdos23Certificate89H8Core.tags46_3  Erdos23Certificate89H8Core.tags46_4  Erdos23Certificate89H8Core.tags46_6
    Erdos23Certificate89H8Core.tagsOK46_2 Erdos23Certificate89H8Core.labelsOK46_2 Erdos23Certificate89H8Core.tagsOK46_3 Erdos23Certificate89H8Core.labelsOK46_3 Erdos23Certificate89H8Core.tagsOK46_4 Erdos23Certificate89H8Core.labelsOK46_4 Erdos23Certificate89H8Core.tagsOK46_6 Erdos23Certificate89H8Core.labelsOK46_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score46_0, Erdos23Certificate89H8Core.score46_1, Erdos23Certificate89H8Core.score46_2, Erdos23Certificate89H8Core.score46_3, Erdos23Certificate89H8Core.score46_4, Erdos23Certificate89H8Core.score46_5, Erdos23Certificate89H8Core.score46_6, Erdos23Certificate89H8Core.score46_7, Erdos23Certificate89H8Core.score46_8, Erdos23Certificate89H8Core.score46_9, Erdos23Certificate89H8Core.score46_10, Erdos23Certificate89H8Core.score46_11, Erdos23Certificate89H8Core.score46_12, Erdos23Certificate89H8Core.score46_13, Erdos23Certificate89H8Core.score46_14, Erdos23Certificate89H8Core.score46_15, Erdos23Certificate89H8Core.score46_16, Erdos23Certificate89H8Core.score46_17, Erdos23Certificate89H8Core.score46_18, Erdos23Certificate89H8Core.score46_19, Erdos23Certificate89H8Core.score46_20, Erdos23Certificate89H8Core.score46_21, Erdos23Certificate89H8Core.score46_22, Erdos23Certificate89H8Core.score46_23, Erdos23Certificate89H8Core.score46_24, Erdos23Certificate89H8Core.score46_25, Erdos23Certificate89H8Core.score46_26, Erdos23Certificate89H8Core.score46_27]
  decide +kernel

end Erdos23Certificate89H8

