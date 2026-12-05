import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B71 : Matrix 8 := fromRows 8 #[6, 9, 1, 2, 0, 0, 0, 0]

def tags71_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK71_2 : checkFootprintTags B71 2 tags71_2 = true := by decide +kernel
theorem labelsOK71_2 : checkTagLabels models2 tags71_2 = true := by decide +kernel

def tags71_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK71_3 : checkFootprintTags B71 3 tags71_3 = true := by decide +kernel
theorem labelsOK71_3 : checkTagLabels models3 tags71_3 = true := by decide +kernel

def tags71_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (3, [0, 1, 2, 4]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (3, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (1, [0, 2, 3, 4]), (1, [0, 2, 3, 5]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (1, [0, 2, 4, 5]), (1, [0, 2, 4, 6]), (1, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [1, 3, 2, 4]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (1, [1, 3, 4, 5]), (1, [1, 3, 4, 6]), (1, [1, 3, 4, 7]), (1, [1, 3, 5, 6]), (1, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK71_4 : checkFootprintTags B71 4 tags71_4 = true := by decide +kernel
theorem labelsOK71_4 : checkTagLabels models4 tags71_4 = true := by decide +kernel

def tags71_6 : List (RootTag 8) := [(13, [0, 1, 3, 2, 4, 5]), (13, [0, 1, 3, 2, 4, 6]), (13, [0, 1, 3, 2, 4, 7]), (13, [0, 1, 3, 2, 5, 6]), (13, [0, 1, 3, 2, 5, 7]), (13, [0, 1, 3, 2, 6, 7]), (3, [0, 1, 2, 4, 5, 6]), (3, [0, 1, 2, 4, 5, 7]), (3, [0, 1, 2, 4, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (3, [1, 0, 3, 4, 5, 6]), (3, [1, 0, 3, 4, 5, 7]), (3, [1, 0, 3, 4, 6, 7]), (3, [1, 0, 3, 5, 6, 7]), (1, [0, 1, 4, 5, 6, 7]), (1, [0, 2, 3, 4, 5, 6]), (1, [0, 2, 3, 4, 5, 7]), (1, [0, 2, 3, 4, 6, 7]), (1, [0, 2, 3, 5, 6, 7]), (1, [0, 2, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (1, [1, 3, 2, 4, 5, 6]), (1, [1, 3, 2, 4, 5, 7]), (1, [1, 3, 2, 4, 6, 7]), (1, [1, 3, 2, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (1, [1, 3, 4, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK71_6 : checkFootprintTags B71 6 tags71_6 = true := by decide +kernel
theorem labelsOK71_6 : checkTagLabels models6 tags71_6 = true := by decide +kernel


theorem score71_0 : Erdos23Certificate89H8.block0 B71 = (68307714962308039680000000000000) := by decide +kernel


theorem score71_1 : fastTagged1 B71 tags71_4 + 0 = (0) := by decide +kernel


theorem score71_2 : Erdos23Certificate89H8.independentPairScore B71 + (tg3 B71 tags71_6 + 0) = (287867908705131659520000000000000) := by decide +kernel


theorem score71_3 : fastTagged4 B71 tags71_4 + 0 = (-28432640758546686891180985608960) := by decide +kernel


theorem score71_4 : taggedBlock4 B71 tags71_6 = (0) := by decide +kernel


theorem score71_5 : Erdos23Certificate89H8.block5 B71 = (0) := by decide +kernel


theorem score71_6 : taggedBlock6 B71 tags71_6 = (-54359641041126220800000000000000) := by decide +kernel


theorem score71_7 : taggedBlock7 B71 tags71_6 = (0) := by decide +kernel


theorem score71_8 : fastTagged15 B71 tags71_4 + 0 = (0) := by decide +kernel


theorem score71_9 : taggedBlock9 B71 tags71_6 = (-13128441446450373120000000000000) := by decide +kernel


theorem score71_10 : fastTagged21 B71 tags71_4 + 0 = (9626733337645645605267720883200) := by decide +kernel


theorem score71_11 : taggedBlock11 B71 tags71_6 = (5982190100234853120000000000000) := by decide +kernel


theorem score71_12 : taggedBlock12 B71 tags71_6 = (0) := by decide +kernel


theorem score71_13 : fastTagged29 B71 tags71_3 + 0 = (340680348430690269953455257600) := by decide +kernel


theorem score71_14 : fastTagged30 B71 tags71_4 + 0 = (-223984798570580047262270515584000) := by decide +kernel


theorem score71_15 : fastTagged31 B71 tags71_4 + 0 = (0) := by decide +kernel


theorem score71_16 : taggedBlock16 B71 tags71_6 = (0) := by decide +kernel


theorem score71_17 : fastTagged37 B71 tags71_3 + 0 = (-10892512296622380386651034931200) := by decide +kernel


theorem score71_18 : taggedBlock18 B71 tags71_6 = (0) := by decide +kernel


theorem score71_19 : fastTagged43 B71 tags71_4 + 0 = (-26113478230304492440496361062400) := by decide +kernel


theorem score71_20 : taggedBlock20 B71 tags71_6 = (0) := by decide +kernel


theorem score71_21 : fastTagged48 B71 tags71_3 + 0 = (-4323064564403214200118775180800) := by decide +kernel


theorem score71_22 : quadFast49 B71 tags71_2 + 0 = (4392789165207195868447960320000) := by decide +kernel


theorem score71_23 : taggedBlock23 B71 tags71_6 = (0) := by decide +kernel


theorem score71_24 : fastTagged51 B71 tags71_2 + 0 = (-491374949077849939176128947200) := by decide +kernel


theorem score71_25 : Erdos23Certificate89H8.block25 B71 = (-64855585449570617856000000000000) := by decide +kernel


theorem score71_26 : taggedBlock26 B71 tags71_6 = (0) := by decide +kernel


theorem score71_27 : Erdos23Certificate89H8.compressedBlock27 B71 = (49921432539071385600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked71 : score (Erdos23Enumeration.matrix 8 0x13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B71 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B71 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B71 x y = Erdos23Certificate89H8Core.B71 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B71 symmetric Erdos23Certificate89H8Core.tags71_2  Erdos23Certificate89H8Core.tags71_3  Erdos23Certificate89H8Core.tags71_4  Erdos23Certificate89H8Core.tags71_6
    Erdos23Certificate89H8Core.tagsOK71_2 Erdos23Certificate89H8Core.labelsOK71_2 Erdos23Certificate89H8Core.tagsOK71_3 Erdos23Certificate89H8Core.labelsOK71_3 Erdos23Certificate89H8Core.tagsOK71_4 Erdos23Certificate89H8Core.labelsOK71_4 Erdos23Certificate89H8Core.tagsOK71_6 Erdos23Certificate89H8Core.labelsOK71_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score71_0, Erdos23Certificate89H8Core.score71_1, Erdos23Certificate89H8Core.score71_2, Erdos23Certificate89H8Core.score71_3, Erdos23Certificate89H8Core.score71_4, Erdos23Certificate89H8Core.score71_5, Erdos23Certificate89H8Core.score71_6, Erdos23Certificate89H8Core.score71_7, Erdos23Certificate89H8Core.score71_8, Erdos23Certificate89H8Core.score71_9, Erdos23Certificate89H8Core.score71_10, Erdos23Certificate89H8Core.score71_11, Erdos23Certificate89H8Core.score71_12, Erdos23Certificate89H8Core.score71_13, Erdos23Certificate89H8Core.score71_14, Erdos23Certificate89H8Core.score71_15, Erdos23Certificate89H8Core.score71_16, Erdos23Certificate89H8Core.score71_17, Erdos23Certificate89H8Core.score71_18, Erdos23Certificate89H8Core.score71_19, Erdos23Certificate89H8Core.score71_20, Erdos23Certificate89H8Core.score71_21, Erdos23Certificate89H8Core.score71_22, Erdos23Certificate89H8Core.score71_23, Erdos23Certificate89H8Core.score71_24, Erdos23Certificate89H8Core.score71_25, Erdos23Certificate89H8Core.score71_26, Erdos23Certificate89H8Core.score71_27]
  decide +kernel

end Erdos23Certificate89H8

