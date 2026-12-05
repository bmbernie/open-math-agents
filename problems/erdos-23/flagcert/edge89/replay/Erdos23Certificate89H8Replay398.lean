import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B398 : Matrix 8 := fromRows 8 #[38, 89, 89, 38, 38, 25, 134, 64]

def tags398_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK398_2 : checkFootprintTags B398 2 tags398_2 = true := by decide +kernel
theorem labelsOK398_2 : checkTagLabels models2 tags398_2 = true := by decide +kernel

def tags398_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [5, 0, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (3, [6, 1, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (3, [6, 2, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK398_3 : checkFootprintTags B398 3 tags398_3 = true := by decide +kernel
theorem labelsOK398_3 : checkTagLabels models3 tags398_3 = true := by decide +kernel

def tags398_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (13, [1, 6, 7, 0]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 6, 5]), (3, [0, 2, 5, 7]), (13, [2, 6, 7, 0]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (1, [6, 7, 0, 3]), (3, [5, 0, 4, 6]), (3, [5, 0, 4, 7]), (1, [6, 7, 0, 4]), (12, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (11, [6, 1, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (3, [3, 1, 5, 7]), (13, [1, 6, 7, 3]), (13, [1, 4, 5, 6]), (3, [4, 1, 5, 7]), (13, [1, 6, 7, 4]), (3, [6, 1, 7, 5]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (13, [2, 3, 5, 6]), (3, [3, 2, 5, 7]), (13, [2, 6, 7, 3]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (13, [2, 6, 7, 4]), (3, [6, 2, 7, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (12, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK398_4 : checkFootprintTags B398 4 tags398_4 = true := by decide +kernel
theorem labelsOK398_4 : checkTagLabels models4 tags398_4 = true := by decide +kernel

def tags398_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 6, 1, 2, 5]), (222, [0, 3, 1, 2, 5, 7]), (3302, [1, 2, 6, 7, 0, 3]), (3576, [0, 4, 6, 1, 2, 5]), (222, [0, 4, 1, 2, 5, 7]), (3302, [1, 2, 6, 7, 0, 4]), (1182, [0, 6, 1, 2, 7, 5]), (1246, [1, 5, 0, 3, 4, 6]), (222, [1, 5, 0, 3, 4, 7]), (1101, [1, 6, 7, 0, 3, 4]), (3298, [1, 5, 6, 7, 0, 3]), (3298, [1, 5, 6, 7, 0, 4]), (1246, [2, 5, 0, 3, 4, 6]), (222, [2, 5, 0, 3, 4, 7]), (1101, [2, 6, 7, 0, 3, 4]), (3298, [2, 5, 6, 7, 0, 3]), (3298, [2, 5, 6, 7, 0, 4]), (1100, [5, 6, 7, 0, 3, 4]), (3576, [1, 2, 5, 3, 4, 6]), (222, [3, 4, 1, 2, 5, 7]), (3302, [1, 2, 6, 7, 3, 4]), (1182, [3, 6, 1, 2, 7, 5]), (1182, [4, 6, 1, 2, 7, 5]), (3298, [1, 5, 6, 7, 3, 4]), (3298, [2, 5, 6, 7, 3, 4])]
theorem tagsOK398_6 : checkFootprintTags B398 6 tags398_6 = true := by decide +kernel
theorem labelsOK398_6 : checkTagLabels models6 tags398_6 = true := by decide +kernel


theorem score398_0 : Erdos23Certificate89H8.block0 B398 = (-47540796594370168320000000000000) := by decide +kernel


theorem score398_1 : fastTagged1 B398 tags398_4 + 0 = (54991317527644299366619941384960) := by decide +kernel


theorem score398_2 : Erdos23Certificate89H8.independentPairScore B398 + (tg3 B398 tags398_6 + 0) = (0) := by decide +kernel


theorem score398_3 : fastTagged4 B398 tags398_4 + 0 = (1907987993782276272631215454080) := by decide +kernel


theorem score398_4 : taggedBlock4 B398 tags398_6 = (-29937103209704581509584816928000) := by decide +kernel


theorem score398_5 : Erdos23Certificate89H8.block5 B398 = (-1525394496800401920000000000000) := by decide +kernel


theorem score398_6 : taggedBlock6 B398 tags398_6 = (-20896258042363458431249895168000) := by decide +kernel


theorem score398_7 : taggedBlock7 B398 tags398_6 = (0) := by decide +kernel


theorem score398_8 : fastTagged15 B398 tags398_4 + 0 = (-5605984939418414302137380628480) := by decide +kernel


theorem score398_9 : taggedBlock9 B398 tags398_6 = (0) := by decide +kernel


theorem score398_10 : fastTagged21 B398 tags398_4 + 0 = (31022063416571194450831113722880) := by decide +kernel


theorem score398_11 : taggedBlock11 B398 tags398_6 = (114357467007155381702340396672000) := by decide +kernel


theorem score398_12 : taggedBlock12 B398 tags398_6 = (-57203350159988229120000000000000) := by decide +kernel


theorem score398_13 : fastTagged29 B398 tags398_3 + 0 = (-2024360050272402901503663187200) := by decide +kernel


theorem score398_14 : fastTagged30 B398 tags398_4 + 0 = (5373813455940400582613754954240) := by decide +kernel


theorem score398_15 : fastTagged31 B398 tags398_4 + 0 = (22686625726138532787485437405440) := by decide +kernel


theorem score398_16 : taggedBlock16 B398 tags398_6 = (-3655525502301544348908963840000) := by decide +kernel


theorem score398_17 : fastTagged37 B398 tags398_3 + 0 = (-13726066408354428621584642812800) := by decide +kernel


theorem score398_18 : taggedBlock18 B398 tags398_6 = (-30540606504771029494539051648000) := by decide +kernel


theorem score398_19 : fastTagged43 B398 tags398_4 + 0 = (29731426239705247006367314659840) := by decide +kernel


theorem score398_20 : taggedBlock20 B398 tags398_6 = (-8319615925570931520000000000000) := by decide +kernel


theorem score398_21 : fastTagged48 B398 tags398_3 + 0 = (-9749196248507834480807980550400) := by decide +kernel


theorem score398_22 : fastTagged49 B398 tags398_2 + 0 = (-11398710911069563696440923328000) := by decide +kernel


theorem score398_23 : taggedBlock23 B398 tags398_6 = (0) := by decide +kernel


theorem score398_24 : fastTagged51 B398 tags398_2 + 0 = (2317579166809723758593363712000) := by decide +kernel


theorem score398_25 : Erdos23Certificate89H8.block25 B398 = (-43545082410443408256000000000000) := by decide +kernel


theorem score398_26 : taggedBlock26 B398 tags398_6 = (0) := by decide +kernel


theorem score398_27 : Erdos23Certificate89H8.compressedBlock27 B398 = (0) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked398 : score (Erdos23Enumeration.matrix 8 0x80365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B398 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B398 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B398 x y = Erdos23Certificate89H8Core.B398 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B398 symmetric Erdos23Certificate89H8Core.tags398_2  Erdos23Certificate89H8Core.tags398_3  Erdos23Certificate89H8Core.tags398_4  Erdos23Certificate89H8Core.tags398_6
    Erdos23Certificate89H8Core.tagsOK398_2 Erdos23Certificate89H8Core.labelsOK398_2 Erdos23Certificate89H8Core.tagsOK398_3 Erdos23Certificate89H8Core.labelsOK398_3 Erdos23Certificate89H8Core.tagsOK398_4 Erdos23Certificate89H8Core.labelsOK398_4 Erdos23Certificate89H8Core.tagsOK398_6 Erdos23Certificate89H8Core.labelsOK398_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score398_0, Erdos23Certificate89H8Core.score398_1, Erdos23Certificate89H8Core.score398_2, Erdos23Certificate89H8Core.score398_3, Erdos23Certificate89H8Core.score398_4, Erdos23Certificate89H8Core.score398_5, Erdos23Certificate89H8Core.score398_6, Erdos23Certificate89H8Core.score398_7, Erdos23Certificate89H8Core.score398_8, Erdos23Certificate89H8Core.score398_9, Erdos23Certificate89H8Core.score398_10, Erdos23Certificate89H8Core.score398_11, Erdos23Certificate89H8Core.score398_12, Erdos23Certificate89H8Core.score398_13, Erdos23Certificate89H8Core.score398_14, Erdos23Certificate89H8Core.score398_15, Erdos23Certificate89H8Core.score398_16, Erdos23Certificate89H8Core.score398_17, Erdos23Certificate89H8Core.score398_18, Erdos23Certificate89H8Core.score398_19, Erdos23Certificate89H8Core.score398_20, Erdos23Certificate89H8Core.score398_21, Erdos23Certificate89H8Core.score398_22, Erdos23Certificate89H8Core.score398_23, Erdos23Certificate89H8Core.score398_24, Erdos23Certificate89H8Core.score398_25, Erdos23Certificate89H8Core.score398_26, Erdos23Certificate89H8Core.score398_27]
  decide +kernel

end Erdos23Certificate89H8
