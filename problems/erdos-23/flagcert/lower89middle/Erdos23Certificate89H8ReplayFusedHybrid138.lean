import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B138 : Matrix 8 := fromRows 8 #[38, 73, 17, 18, 140, 65, 34, 16]

def tags138_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK138_2 : checkFootprintTags B138 2 tags138_2 = true := by decide +kernel
theorem labelsOK138_2 : checkTagLabels models2 tags138_2 = true := by decide +kernel

def tags138_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (1, [4, 7, 0]), (3, [5, 0, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [4, 7, 1]), (3, [6, 1, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [4, 3, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [4, 7, 5]), (1, [4, 7, 6]), (1, [5, 6, 7])]
theorem tagsOK138_3 : checkFootprintTags B138 3 tags138_3 = true := by decide +kernel
theorem labelsOK138_3 : checkTagLabels models3 tags138_3 = true := by decide +kernel

def tags138_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (12, [0, 4, 7, 1]), (30, [0, 6, 1, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (13, [2, 4, 7, 0]), (13, [0, 5, 6, 2]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (3, [4, 3, 7, 0]), (3, [5, 0, 6, 3]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 6, 4]), (12, [0, 4, 7, 5]), (1, [4, 7, 0, 6]), (3, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (3, [4, 2, 7, 1]), (3, [6, 1, 5, 2]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (13, [3, 4, 7, 1]), (13, [1, 6, 5, 3]), (1, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (3, [6, 1, 5, 4]), (1, [4, 7, 1, 5]), (12, [1, 4, 7, 6]), (3, [6, 1, 5, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (11, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (3, [4, 2, 7, 5]), (3, [4, 2, 7, 6]), (1, [5, 6, 2, 7]), (12, [3, 5, 6, 4]), (3, [4, 3, 7, 5]), (3, [4, 3, 7, 6]), (1, [5, 6, 3, 7]), (12, [4, 5, 6, 7])]
theorem tagsOK138_4 : checkFootprintTags B138 4 tags138_4 = true := by decide +kernel
theorem labelsOK138_4 : checkTagLabels models4 tags138_4 = true := by decide +kernel

def tags138_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (1260, [4, 0, 1, 3, 2, 7]), (1197, [0, 1, 6, 5, 3, 2]), (77, [0, 1, 3, 2, 5, 7]), (77, [1, 0, 2, 3, 6, 7]), (3298, [0, 6, 2, 4, 1, 5]), (1110, [0, 4, 2, 7, 1, 5]), (1196, [1, 4, 2, 0, 7, 6]), (94, [0, 6, 1, 5, 2, 7]), (3298, [1, 5, 3, 4, 0, 6]), (1196, [0, 4, 3, 1, 7, 5]), (1110, [1, 4, 3, 7, 0, 6]), (94, [1, 5, 0, 6, 3, 7]), (3296, [0, 6, 4, 7, 1, 5]), (1196, [4, 5, 0, 2, 6, 3]), (1110, [4, 0, 2, 5, 3, 7]), (77, [4, 2, 0, 3, 7, 6]), (13, [0, 5, 6, 2, 3, 7]), (1196, [4, 5, 0, 2, 6, 7]), (1108, [4, 5, 0, 6, 3, 7]), (1196, [4, 6, 1, 3, 5, 2]), (77, [4, 3, 1, 2, 7, 5]), (1110, [4, 1, 3, 6, 2, 7]), (13, [1, 6, 5, 3, 2, 7]), (1108, [4, 6, 1, 5, 2, 7]), (1196, [4, 6, 1, 3, 5, 7]), (1100, [4, 5, 6, 2, 3, 7])]
theorem tagsOK138_6 : checkFootprintTags B138 6 tags138_6 = true := by decide +kernel
theorem labelsOK138_6 : checkTagLabels models6 tags138_6 = true := by decide +kernel


theorem score138_0 : Erdos23Certificate89H8.block0 B138 = (-8924626075477432320000000000000) := by decide +kernel


theorem score138_1 : fastTagged1 B138 tags138_4 + 0 = (9034806036675300240072504067200) := by decide +kernel


theorem score138_2 : Erdos23Certificate89H8.independentPairScore B138 + (tg3 B138 tags138_6 + 0) = (0) := by decide +kernel


theorem score138_3 : fastTagged4 B138 tags138_4 + 0 = (1512748784919044461659463380480) := by decide +kernel


theorem score138_4 : taggedBlock4 B138 tags138_6 = (12778087376913950795481949248000) := by decide +kernel


theorem score138_5 : Erdos23Certificate89H8.block5 B138 = (-551508645988016640000000000000) := by decide +kernel


theorem score138_6 : taggedBlock6 B138 tags138_6 = (0) := by decide +kernel


theorem score138_7 : taggedBlock7 B138 tags138_6 = (0) := by decide +kernel


theorem score138_8 : fastTagged15 B138 tags138_4 + 0 = (1406794118248492669560939782400) := by decide +kernel


theorem score138_9 : taggedBlock9 B138 tags138_6 = (-403799886129689280000000000000) := by decide +kernel


theorem score138_10 : fastTagged21 B138 tags138_4 + 0 = (-3503488347054983439021172343040) := by decide +kernel


theorem score138_11 : taggedBlock11 B138 tags138_6 = (-17722823493921838280571933504000) := by decide +kernel


theorem score138_12 : taggedBlock12 B138 tags138_6 = (-14720953152065262145390492992000) := by decide +kernel


theorem score138_13 : memoGram29 B138 tags138_3 + 0 = (4552034252495677898574356409600) := by decide +kernel


theorem score138_14 : fusedGram30 B138 tags138_4 + 0 = (-95955131589211457562548102400) := by decide +kernel


theorem score138_15 : fastTagged31 B138 tags138_4 + 0 = (3799236333962397719859921868800) := by decide +kernel


theorem score138_16 : taggedBlock16 B138 tags138_6 = (-3374764262337612228287132160000) := by decide +kernel


theorem score138_17 : memoGram37 B138 tags138_3 + 0 = (-274698847076664201751408464000) := by decide +kernel


theorem score138_18 : taggedBlock18 B138 tags138_6 = (6294834928124930880000000000000) := by decide +kernel


theorem score138_19 : fastTagged43 B138 tags138_4 + 0 = (10553000764067887096544855546880) := by decide +kernel


theorem score138_20 : taggedBlock20 B138 tags138_6 = (872458973389301760000000000000) := by decide +kernel


theorem score138_21 : memoGram48 B138 tags138_3 + 0 = (6455854003306272781862290444800) := by decide +kernel


theorem score138_22 : quadFast49 B138 tags138_2 + 0 = (227952954176097753938079360000) := by decide +kernel


theorem score138_23 : taggedBlock23 B138 tags138_6 = (0) := by decide +kernel


theorem score138_24 : memoGram51 B138 tags138_2 + 0 = (-201361798497171312729541612800) := by decide +kernel


theorem score138_25 : Erdos23Certificate89H8.block25 B138 = (-8005366737351244800000000000000) := by decide +kernel


theorem score138_26 : taggedBlock26 B138 tags138_6 = (0) := by decide +kernel


theorem score138_27 : Erdos23Certificate89H8.compressedBlock27 B138 = (171470901569425920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked138 : score (Erdos23Enumeration.matrix 8 0x2110713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B138 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B138 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B138 x y = Erdos23Certificate89H8Core.B138 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B138 symmetric Erdos23Certificate89H8Core.tags138_2  Erdos23Certificate89H8Core.tags138_3  Erdos23Certificate89H8Core.tags138_4  Erdos23Certificate89H8Core.tags138_6
    Erdos23Certificate89H8Core.tagsOK138_2 Erdos23Certificate89H8Core.labelsOK138_2 Erdos23Certificate89H8Core.tagsOK138_3 Erdos23Certificate89H8Core.labelsOK138_3 Erdos23Certificate89H8Core.tagsOK138_4 Erdos23Certificate89H8Core.labelsOK138_4 Erdos23Certificate89H8Core.tagsOK138_6 Erdos23Certificate89H8Core.labelsOK138_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score138_0, Erdos23Certificate89H8Core.score138_1, Erdos23Certificate89H8Core.score138_2, Erdos23Certificate89H8Core.score138_3, Erdos23Certificate89H8Core.score138_4, Erdos23Certificate89H8Core.score138_5, Erdos23Certificate89H8Core.score138_6, Erdos23Certificate89H8Core.score138_7, Erdos23Certificate89H8Core.score138_8, Erdos23Certificate89H8Core.score138_9, Erdos23Certificate89H8Core.score138_10, Erdos23Certificate89H8Core.score138_11, Erdos23Certificate89H8Core.score138_12, Erdos23Certificate89H8Core.score138_13, Erdos23Certificate89H8Core.score138_14, Erdos23Certificate89H8Core.score138_15, Erdos23Certificate89H8Core.score138_16, Erdos23Certificate89H8Core.score138_17, Erdos23Certificate89H8Core.score138_18, Erdos23Certificate89H8Core.score138_19, Erdos23Certificate89H8Core.score138_20, Erdos23Certificate89H8Core.score138_21, Erdos23Certificate89H8Core.score138_22, Erdos23Certificate89H8Core.score138_23, Erdos23Certificate89H8Core.score138_24, Erdos23Certificate89H8Core.score138_25, Erdos23Certificate89H8Core.score138_26, Erdos23Certificate89H8Core.score138_27]
  decide +kernel

end Erdos23Certificate89H8
