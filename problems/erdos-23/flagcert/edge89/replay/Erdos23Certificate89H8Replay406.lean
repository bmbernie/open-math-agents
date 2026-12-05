import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B406 : Matrix 8 := fromRows 8 #[230, 25, 25, 230, 102, 25, 25, 9]

def tags406_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (1, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK406_2 : checkFootprintTags B406 2 tags406_2 = true := by decide +kernel
theorem labelsOK406_2 : checkTagLabels models2 tags406_2 = true := by decide +kernel

def tags406_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (3, [6, 0, 3]), (3, [7, 0, 3]), (3, [5, 0, 4]), (3, [6, 0, 4]), (1, [0, 7, 4]), (3, [0, 5, 6]), (3, [0, 5, 7]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (3, [3, 1, 7]), (3, [4, 1, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [3, 2, 6]), (3, [3, 2, 7]), (3, [4, 2, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (3, [6, 3, 4]), (1, [3, 7, 4]), (3, [3, 5, 6]), (3, [3, 5, 7]), (3, [3, 6, 7]), (3, [4, 5, 6]), (1, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK406_3 : checkFootprintTags B406 3 tags406_3 = true := by decide +kernel
theorem labelsOK406_3 : checkTagLabels models3 tags406_3 = true := by decide +kernel

def tags406_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (30, [0, 3, 1, 6]), (30, [0, 3, 1, 7]), (30, [0, 4, 1, 5]), (30, [0, 4, 1, 6]), (13, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (11, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (30, [0, 3, 2, 6]), (30, [0, 3, 2, 7]), (30, [0, 4, 2, 5]), (30, [0, 4, 2, 6]), (13, [0, 2, 4, 7]), (11, [0, 2, 5, 6]), (11, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (11, [6, 0, 3, 4]), (3, [7, 0, 3, 4]), (30, [0, 3, 5, 6]), (30, [0, 3, 5, 7]), (30, [0, 3, 6, 7]), (30, [0, 4, 5, 6]), (13, [0, 5, 4, 7]), (13, [0, 6, 4, 7]), (11, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (11, [3, 1, 2, 6]), (11, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (30, [1, 5, 3, 4]), (30, [1, 6, 3, 4]), (13, [1, 3, 7, 4]), (11, [3, 1, 5, 6]), (11, [3, 1, 5, 7]), (11, [3, 1, 6, 7]), (11, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (3, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (30, [2, 5, 3, 4]), (30, [2, 6, 3, 4]), (13, [2, 3, 7, 4]), (11, [3, 2, 5, 6]), (11, [3, 2, 5, 7]), (11, [3, 2, 6, 7]), (11, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (3, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (30, [3, 4, 5, 6]), (13, [3, 5, 4, 7]), (13, [3, 6, 4, 7]), (11, [3, 5, 6, 7]), (3, [4, 5, 6, 7])]
theorem tagsOK406_4 : checkFootprintTags B406 4 tags406_4 = true := by decide +kernel
theorem labelsOK406_4 : checkTagLabels models4 tags406_4 = true := by decide +kernel

def tags406_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (7672, [0, 3, 4, 1, 2, 6]), (3576, [0, 3, 4, 1, 2, 7]), (3294, [0, 3, 1, 2, 5, 6]), (3294, [0, 3, 1, 2, 5, 7]), (3294, [0, 3, 1, 2, 6, 7]), (3294, [0, 4, 1, 2, 5, 6]), (1246, [0, 4, 1, 2, 5, 7]), (1246, [0, 4, 1, 2, 6, 7]), (1099, [0, 1, 2, 5, 6, 7]), (7672, [0, 3, 4, 1, 5, 6]), (3576, [0, 3, 4, 1, 5, 7]), (3576, [0, 3, 4, 1, 6, 7]), (3294, [0, 3, 1, 5, 6, 7]), (1246, [0, 4, 1, 5, 6, 7]), (7672, [0, 3, 4, 2, 5, 6]), (3576, [0, 3, 4, 2, 5, 7]), (3576, [0, 3, 4, 2, 6, 7]), (3294, [0, 3, 2, 5, 6, 7]), (1246, [0, 4, 2, 5, 6, 7]), (3576, [0, 3, 4, 5, 6, 7]), (3294, [3, 4, 1, 2, 5, 6]), (1246, [3, 4, 1, 2, 5, 7]), (1246, [3, 4, 1, 2, 6, 7]), (1099, [3, 1, 2, 5, 6, 7]), (75, [4, 1, 2, 5, 6, 7]), (1246, [3, 4, 1, 5, 6, 7]), (1246, [3, 4, 2, 5, 6, 7])]
theorem tagsOK406_6 : checkFootprintTags B406 6 tags406_6 = true := by decide +kernel
theorem labelsOK406_6 : checkTagLabels models6 tags406_6 = true := by decide +kernel


theorem score406_0 : Erdos23Certificate89H8.block0 B406 = (-73284910273631992320000000000000) := by decide +kernel


theorem score406_1 : fastTagged1 B406 tags406_4 + 0 = (0) := by decide +kernel


theorem score406_2 : Erdos23Certificate89H8.independentPairScore B406 + (tg3 B406 tags406_6 + 0) = (0) := by decide +kernel


theorem score406_3 : fastTagged4 B406 tags406_4 + 0 = (2192813205005399521094750914560) := by decide +kernel


theorem score406_4 : taggedBlock4 B406 tags406_6 = (41860407981674232628468382592000) := by decide +kernel


theorem score406_5 : Erdos23Certificate89H8.block5 B406 = (-10396959289181498880000000000000) := by decide +kernel


theorem score406_6 : taggedBlock6 B406 tags406_6 = (0) := by decide +kernel


theorem score406_7 : taggedBlock7 B406 tags406_6 = (0) := by decide +kernel


theorem score406_8 : fastTagged15 B406 tags406_4 + 0 = (17554069101385110741126042908160) := by decide +kernel


theorem score406_9 : taggedBlock9 B406 tags406_6 = (0) := by decide +kernel


theorem score406_10 : fastTagged21 B406 tags406_4 + 0 = (26909745847761298398712825651200) := by decide +kernel


theorem score406_11 : taggedBlock11 B406 tags406_6 = (-5371398383530798080000000000000) := by decide +kernel


theorem score406_12 : taggedBlock12 B406 tags406_6 = (0) := by decide +kernel


theorem score406_13 : fastTagged29 B406 tags406_3 + 0 = (1340169007031027239288152268800) := by decide +kernel


theorem score406_14 : fastTagged30 B406 tags406_4 + 0 = (0) := by decide +kernel


theorem score406_15 : fastTagged31 B406 tags406_4 + 0 = (-1275254033022805573489885056000) := by decide +kernel


theorem score406_16 : taggedBlock16 B406 tags406_6 = (0) := by decide +kernel


theorem score406_17 : fastTagged37 B406 tags406_3 + 0 = (-2585950617248870670676297728000) := by decide +kernel


theorem score406_18 : taggedBlock18 B406 tags406_6 = (28640433242774941588265836032000) := by decide +kernel


theorem score406_19 : fastTagged43 B406 tags406_4 + 0 = (48049631084947912394504149509120) := by decide +kernel


theorem score406_20 : taggedBlock20 B406 tags406_6 = (-81947164739108739840000000000000) := by decide +kernel


theorem score406_21 : fastTagged48 B406 tags406_3 + 0 = (4050593408006776809763364102400) := by decide +kernel


theorem score406_22 : fastTagged49 B406 tags406_2 + 0 = (-391025970292079533002508224000) := by decide +kernel


theorem score406_23 : taggedBlock23 B406 tags406_6 = (0) := by decide +kernel


theorem score406_24 : fastTagged51 B406 tags406_2 + 0 = (-1595414211766607374889246438400) := by decide +kernel


theorem score406_25 : Erdos23Certificate89H8.block25 B406 = (6674945064412052736000000000000) := by decide +kernel


theorem score406_26 : taggedBlock26 B406 tags406_6 = (-188942776866264960000000000000) := by decide +kernel


theorem score406_27 : Erdos23Certificate89H8.compressedBlock27 B406 = (-343499416180240320000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked406 : score (Erdos23Enumeration.matrix 8 0x12ce5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B406 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B406 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B406 x y = Erdos23Certificate89H8Core.B406 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B406 symmetric Erdos23Certificate89H8Core.tags406_2  Erdos23Certificate89H8Core.tags406_3  Erdos23Certificate89H8Core.tags406_4  Erdos23Certificate89H8Core.tags406_6
    Erdos23Certificate89H8Core.tagsOK406_2 Erdos23Certificate89H8Core.labelsOK406_2 Erdos23Certificate89H8Core.tagsOK406_3 Erdos23Certificate89H8Core.labelsOK406_3 Erdos23Certificate89H8Core.tagsOK406_4 Erdos23Certificate89H8Core.labelsOK406_4 Erdos23Certificate89H8Core.tagsOK406_6 Erdos23Certificate89H8Core.labelsOK406_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score406_0, Erdos23Certificate89H8Core.score406_1, Erdos23Certificate89H8Core.score406_2, Erdos23Certificate89H8Core.score406_3, Erdos23Certificate89H8Core.score406_4, Erdos23Certificate89H8Core.score406_5, Erdos23Certificate89H8Core.score406_6, Erdos23Certificate89H8Core.score406_7, Erdos23Certificate89H8Core.score406_8, Erdos23Certificate89H8Core.score406_9, Erdos23Certificate89H8Core.score406_10, Erdos23Certificate89H8Core.score406_11, Erdos23Certificate89H8Core.score406_12, Erdos23Certificate89H8Core.score406_13, Erdos23Certificate89H8Core.score406_14, Erdos23Certificate89H8Core.score406_15, Erdos23Certificate89H8Core.score406_16, Erdos23Certificate89H8Core.score406_17, Erdos23Certificate89H8Core.score406_18, Erdos23Certificate89H8Core.score406_19, Erdos23Certificate89H8Core.score406_20, Erdos23Certificate89H8Core.score406_21, Erdos23Certificate89H8Core.score406_22, Erdos23Certificate89H8Core.score406_23, Erdos23Certificate89H8Core.score406_24, Erdos23Certificate89H8Core.score406_25, Erdos23Certificate89H8Core.score406_26, Erdos23Certificate89H8Core.score406_27]
  decide +kernel

end Erdos23Certificate89H8
