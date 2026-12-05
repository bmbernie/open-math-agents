import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B121 : Matrix 8 := fromRows 8 #[102, 9, 17, 18, 12, 129, 129, 96]

def tags121_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK121_2 : checkFootprintTags B121 2 tags121_2 = true := by decide +kernel
theorem labelsOK121_2 : checkTagLabels models2 tags121_2 = true := by decide +kernel

def tags121_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (3, [5, 0, 7]), (3, [6, 0, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (1, [6, 7, 1]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (1, [6, 7, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (1, [6, 7, 3]), (0, [4, 5, 6]), (1, [5, 7, 4]), (1, [6, 7, 4]), (3, [7, 5, 6])]
theorem tagsOK121_3 : checkFootprintTags B121 3 tags121_3 = true := by decide +kernel
theorem labelsOK121_3 : checkTagLabels models3 tags121_3 = true := by decide +kernel

def tags121_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 5, 7, 1]), (13, [0, 6, 7, 1]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (13, [0, 6, 7, 2]), (12, [0, 3, 4, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (3, [0, 5, 6, 3]), (3, [5, 0, 7, 3]), (3, [6, 0, 7, 3]), (3, [0, 5, 6, 4]), (3, [5, 0, 7, 4]), (3, [6, 0, 7, 4]), (30, [0, 7, 5, 6]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (1, [6, 7, 1, 2]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (1, [1, 3, 5, 6]), (12, [1, 5, 7, 3]), (12, [1, 6, 7, 3]), (0, [1, 4, 5, 6]), (1, [5, 7, 1, 4]), (1, [6, 7, 1, 4]), (3, [7, 5, 6, 1]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (1, [5, 7, 2, 3]), (1, [6, 7, 2, 3]), (1, [2, 4, 5, 6]), (12, [2, 5, 7, 4]), (12, [2, 6, 7, 4]), (3, [7, 5, 6, 2]), (1, [3, 4, 5, 6]), (12, [3, 5, 7, 4]), (12, [3, 6, 7, 4]), (3, [7, 5, 6, 3]), (3, [7, 5, 6, 4])]
theorem tagsOK121_4 : checkFootprintTags B121 4 tags121_4 = true := by decide +kernel
theorem labelsOK121_4 : checkTagLabels models4 tags121_4 = true := by decide +kernel

def tags121_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1101, [0, 1, 3, 2, 5, 6]), (1187, [0, 1, 5, 7, 3, 2]), (1187, [0, 1, 6, 7, 3, 2]), (1101, [0, 2, 4, 1, 5, 6]), (1187, [0, 2, 5, 7, 4, 1]), (1187, [0, 2, 6, 7, 4, 1]), (1118, [0, 7, 5, 6, 1, 2]), (1110, [0, 3, 1, 4, 5, 6]), (1196, [3, 5, 0, 1, 7, 4]), (1196, [3, 6, 0, 1, 7, 4]), (3298, [0, 7, 1, 3, 5, 6]), (94, [0, 7, 5, 6, 1, 4]), (1110, [0, 4, 2, 3, 5, 6]), (1196, [4, 5, 0, 2, 7, 3]), (1196, [4, 6, 0, 2, 7, 3]), (94, [0, 7, 5, 6, 2, 3]), (3298, [0, 7, 2, 4, 5, 6]), (3296, [0, 7, 3, 4, 5, 6]), (13, [3, 4, 2, 1, 5, 6]), (1185, [3, 4, 5, 7, 2, 1]), (1185, [3, 4, 6, 7, 2, 1]), (76, [7, 1, 3, 5, 6, 2]), (76, [7, 2, 4, 5, 6, 1]), (1108, [3, 7, 5, 6, 1, 4]), (1108, [4, 7, 5, 6, 2, 3])]
theorem tagsOK121_6 : checkFootprintTags B121 6 tags121_6 = true := by decide +kernel
theorem labelsOK121_6 : checkTagLabels models6 tags121_6 = true := by decide +kernel


theorem score121_0 : Erdos23Certificate89H8.block0 B121 = (-8924626075477432320000000000000) := by decide +kernel


theorem score121_1 : fastTagged1 B121 tags121_4 + 0 = (2815916643820087390579330414080) := by decide +kernel


theorem score121_2 : Erdos23Certificate89H8.independentPairScore B121 + (tg3 B121 tags121_6 + 0) = (0) := by decide +kernel


theorem score121_3 : fastTagged4 B121 tags121_4 + 0 = (830619969528914076430917398400) := by decide +kernel


theorem score121_4 : taggedBlock4 B121 tags121_6 = (-9330715701765530845681220928000) := by decide +kernel


theorem score121_5 : Erdos23Certificate89H8.block5 B121 = (-275754322994008320000000000000) := by decide +kernel


theorem score121_6 : taggedBlock6 B121 tags121_6 = (0) := by decide +kernel


theorem score121_7 : taggedBlock7 B121 tags121_6 = (0) := by decide +kernel


theorem score121_8 : fastTagged15 B121 tags121_4 + 0 = (23944078099174947206434477240320) := by decide +kernel


theorem score121_9 : taggedBlock9 B121 tags121_6 = (-2329372719096236352000000000000) := by decide +kernel


theorem score121_10 : fastTagged21 B121 tags121_4 + 0 = (-5514606646249893988939503655680) := by decide +kernel


theorem score121_11 : taggedBlock11 B121 tags121_6 = (941242169303667212925791232000) := by decide +kernel


theorem score121_12 : taggedBlock12 B121 tags121_6 = (294614804328500003776420608000) := by decide +kernel


theorem score121_13 : memoGram29 B121 tags121_3 + 0 = (-2439940679379531989516968358400) := by decide +kernel


theorem score121_14 : fusedGram30 B121 tags121_4 + 0 = (-532172062916797396645749415680) := by decide +kernel


theorem score121_15 : fastTagged31 B121 tags121_4 + 0 = (-3348323155972762115472015605760) := by decide +kernel


theorem score121_16 : taggedBlock16 B121 tags121_6 = (3412208673546731842919446080000) := by decide +kernel


theorem score121_17 : memoGram37 B121 tags121_3 + 0 = (12370222223253496745058688819200) := by decide +kernel


theorem score121_18 : taggedBlock18 B121 tags121_6 = (16585700999168568960000000000000) := by decide +kernel


theorem score121_19 : fastTagged43 B121 tags121_4 + 0 = (-5856090951930324931347174132480) := by decide +kernel


theorem score121_20 : taggedBlock20 B121 tags121_6 = (-15023386649417287680000000000000) := by decide +kernel


theorem score121_21 : memoGram48 B121 tags121_3 + 0 = (5990108460525964994470912214400) := by decide +kernel


theorem score121_22 : quadFast49 B121 tags121_2 + 0 = (1902470232652874028846713088000) := by decide +kernel


theorem score121_23 : taggedBlock23 B121 tags121_6 = (-1822514203696032000000000000000) := by decide +kernel


theorem score121_24 : memoGram51 B121 tags121_2 + 0 = (-4360546762793617116337293600000) := by decide +kernel


theorem score121_25 : Erdos23Certificate89H8.block25 B121 = (-4214681977400560512000000000000) := by decide +kernel


theorem score121_26 : taggedBlock26 B121 tags121_6 = (0) := by decide +kernel


theorem score121_27 : Erdos23Certificate89H8.compressedBlock27 B121 = (-5234039704335435840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked121 : score (Erdos23Enumeration.matrix 8 0xc008713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B121 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B121 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B121 x y = Erdos23Certificate89H8Core.B121 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B121 symmetric Erdos23Certificate89H8Core.tags121_2  Erdos23Certificate89H8Core.tags121_3  Erdos23Certificate89H8Core.tags121_4  Erdos23Certificate89H8Core.tags121_6
    Erdos23Certificate89H8Core.tagsOK121_2 Erdos23Certificate89H8Core.labelsOK121_2 Erdos23Certificate89H8Core.tagsOK121_3 Erdos23Certificate89H8Core.labelsOK121_3 Erdos23Certificate89H8Core.tagsOK121_4 Erdos23Certificate89H8Core.labelsOK121_4 Erdos23Certificate89H8Core.tagsOK121_6 Erdos23Certificate89H8Core.labelsOK121_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score121_0, Erdos23Certificate89H8Core.score121_1, Erdos23Certificate89H8Core.score121_2, Erdos23Certificate89H8Core.score121_3, Erdos23Certificate89H8Core.score121_4, Erdos23Certificate89H8Core.score121_5, Erdos23Certificate89H8Core.score121_6, Erdos23Certificate89H8Core.score121_7, Erdos23Certificate89H8Core.score121_8, Erdos23Certificate89H8Core.score121_9, Erdos23Certificate89H8Core.score121_10, Erdos23Certificate89H8Core.score121_11, Erdos23Certificate89H8Core.score121_12, Erdos23Certificate89H8Core.score121_13, Erdos23Certificate89H8Core.score121_14, Erdos23Certificate89H8Core.score121_15, Erdos23Certificate89H8Core.score121_16, Erdos23Certificate89H8Core.score121_17, Erdos23Certificate89H8Core.score121_18, Erdos23Certificate89H8Core.score121_19, Erdos23Certificate89H8Core.score121_20, Erdos23Certificate89H8Core.score121_21, Erdos23Certificate89H8Core.score121_22, Erdos23Certificate89H8Core.score121_23, Erdos23Certificate89H8Core.score121_24, Erdos23Certificate89H8Core.score121_25, Erdos23Certificate89H8Core.score121_26, Erdos23Certificate89H8Core.score121_27]
  decide +kernel

end Erdos23Certificate89H8
