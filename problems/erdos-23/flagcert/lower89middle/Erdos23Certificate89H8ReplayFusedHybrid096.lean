import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B96 : Matrix 8 := fromRows 8 #[6, 73, 81, 162, 36, 24, 6, 8]

def tags96_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK96_2 : checkFootprintTags B96 2 tags96_2 = true := by decide +kernel
theorem labelsOK96_2 : checkTagLabels models2 tags96_2 = true := by decide +kernel

def tags96_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [3, 7, 0]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (1, [3, 7, 2]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 7, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (1, [3, 7, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK96_3 : checkFootprintTags B96 3 tags96_3 = true := by decide +kernel
theorem labelsOK96_3 : checkTagLabels models3 tags96_3 = true := by decide +kernel

def tags96_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (3, [1, 0, 6, 5]), (1, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (12, [0, 3, 7, 2]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (1, [3, 7, 0, 4]), (1, [3, 5, 0, 6]), (3, [3, 5, 7, 0]), (1, [3, 7, 0, 6]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (3, [3, 1, 7, 2]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (3, [3, 1, 7, 4]), (13, [1, 3, 5, 6]), (11, [3, 1, 5, 7]), (13, [1, 3, 7, 6]), (12, [1, 4, 5, 6]), (1, [4, 5, 1, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (12, [2, 3, 7, 4]), (12, [2, 3, 5, 6]), (3, [3, 5, 7, 2]), (12, [2, 3, 7, 6]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (13, [3, 5, 4, 7]), (1, [3, 7, 4, 6]), (3, [3, 5, 7, 6]), (1, [4, 5, 6, 7])]
theorem tagsOK96_4 : checkFootprintTags B96 4 tags96_4 = true := by decide +kernel
theorem labelsOK96_4 : checkTagLabels models4 tags96_4 = true := by decide +kernel

def tags96_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (1196, [2, 3, 1, 0, 7, 4]), (3298, [1, 2, 3, 5, 0, 6]), (1110, [3, 0, 1, 2, 5, 7]), (3298, [1, 2, 3, 7, 0, 6]), (3298, [2, 1, 4, 5, 0, 6]), (86, [0, 4, 2, 5, 1, 7]), (94, [2, 1, 0, 6, 4, 7]), (30, [0, 6, 1, 2, 5, 7]), (1110, [1, 5, 3, 4, 0, 6]), (1187, [3, 1, 5, 4, 0, 7]), (77, [1, 3, 7, 0, 6, 4]), (1109, [1, 3, 5, 7, 0, 6]), (76, [1, 4, 5, 0, 6, 7]), (1110, [2, 5, 4, 3, 0, 6]), (1196, [2, 3, 5, 4, 7, 0]), (1100, [2, 3, 7, 0, 4, 6]), (1108, [2, 3, 5, 7, 0, 6]), (77, [2, 4, 5, 0, 6, 7]), (13, [3, 5, 4, 7, 0, 6]), (3440, [1, 2, 5, 4, 3, 6]), (1110, [3, 4, 5, 2, 1, 7]), (1196, [2, 3, 1, 6, 7, 4]), (1110, [3, 6, 1, 2, 5, 7]), (86, [4, 6, 2, 1, 5, 7]), (1187, [3, 1, 5, 4, 6, 7]), (1196, [2, 3, 5, 4, 7, 6])]
theorem tagsOK96_6 : checkFootprintTags B96 6 tags96_6 = true := by decide +kernel
theorem labelsOK96_6 : checkTagLabels models6 tags96_6 = true := by decide +kernel


theorem score96_0 : Erdos23Certificate89H8.block0 B96 = (-8924626075477432320000000000000) := by decide +kernel


theorem score96_1 : fastTagged1 B96 tags96_4 + 0 = (-20431016174923315848139962360960) := by decide +kernel


theorem score96_2 : Erdos23Certificate89H8.independentPairScore B96 + (tg3 B96 tags96_6 + 0) = (0) := by decide +kernel


theorem score96_3 : fastTagged4 B96 tags96_4 + 0 = (-842472834483255151346766953280) := by decide +kernel


theorem score96_4 : taggedBlock4 B96 tags96_6 = (0) := by decide +kernel


theorem score96_5 : Erdos23Certificate89H8.block5 B96 = (-313789402027664640000000000000) := by decide +kernel


theorem score96_6 : taggedBlock6 B96 tags96_6 = (0) := by decide +kernel


theorem score96_7 : taggedBlock7 B96 tags96_6 = (-23252709299426327747749149504000) := by decide +kernel


theorem score96_8 : fastTagged15 B96 tags96_4 + 0 = (-2049159568630016374404172755840) := by decide +kernel


theorem score96_9 : taggedBlock9 B96 tags96_6 = (28470357208747127520000000000000) := by decide +kernel


theorem score96_10 : fastTagged21 B96 tags96_4 + 0 = (-4279926336745126877187871046400) := by decide +kernel


theorem score96_11 : taggedBlock11 B96 tags96_6 = (44735039580887260447859222976000) := by decide +kernel


theorem score96_12 : taggedBlock12 B96 tags96_6 = (18815124880269657105059855808000) := by decide +kernel


theorem score96_13 : memoGram29 B96 tags96_3 + 0 = (-1311942751172816379302529043200) := by decide +kernel


theorem score96_14 : fusedGram30 B96 tags96_4 + 0 = (-4754935993689324634005317986560) := by decide +kernel


theorem score96_15 : fastTagged31 B96 tags96_4 + 0 = (-4142365274576961252574277018880) := by decide +kernel


theorem score96_16 : taggedBlock16 B96 tags96_6 = (-7966464312207224802836309760000) := by decide +kernel


theorem score96_17 : memoGram37 B96 tags96_3 + 0 = (-11968899307593339825669911155200) := by decide +kernel


theorem score96_18 : taggedBlock18 B96 tags96_6 = (-7728810234192432000000000000000) := by decide +kernel


theorem score96_19 : fastTagged43 B96 tags96_4 + 0 = (-11458017261549167410737472193280) := by decide +kernel


theorem score96_20 : taggedBlock20 B96 tags96_6 = (27508900259146743360000000000000) := by decide +kernel


theorem score96_21 : memoGram48 B96 tags96_3 + 0 = (-5316721943382177628742874432000) := by decide +kernel


theorem score96_22 : quadFast49 B96 tags96_2 + 0 = (-5711481197240680237914901440000) := by decide +kernel


theorem score96_23 : taggedBlock23 B96 tags96_6 = (0) := by decide +kernel


theorem score96_24 : memoGram51 B96 tags96_2 + 0 = (-178755451622939579013476928000) := by decide +kernel


theorem score96_25 : Erdos23Certificate89H8.block25 B96 = (275879541361197312000000000000) := by decide +kernel


theorem score96_26 : taggedBlock26 B96 tags96_6 = (0) := by decide +kernel


theorem score96_27 : Erdos23Certificate89H8.compressedBlock27 B96 = (729710034793850880000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked96 : score (Erdos23Enumeration.matrix 8 0x1036113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B96 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B96 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B96 x y = Erdos23Certificate89H8Core.B96 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B96 symmetric Erdos23Certificate89H8Core.tags96_2  Erdos23Certificate89H8Core.tags96_3  Erdos23Certificate89H8Core.tags96_4  Erdos23Certificate89H8Core.tags96_6
    Erdos23Certificate89H8Core.tagsOK96_2 Erdos23Certificate89H8Core.labelsOK96_2 Erdos23Certificate89H8Core.tagsOK96_3 Erdos23Certificate89H8Core.labelsOK96_3 Erdos23Certificate89H8Core.tagsOK96_4 Erdos23Certificate89H8Core.labelsOK96_4 Erdos23Certificate89H8Core.tagsOK96_6 Erdos23Certificate89H8Core.labelsOK96_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score96_0, Erdos23Certificate89H8Core.score96_1, Erdos23Certificate89H8Core.score96_2, Erdos23Certificate89H8Core.score96_3, Erdos23Certificate89H8Core.score96_4, Erdos23Certificate89H8Core.score96_5, Erdos23Certificate89H8Core.score96_6, Erdos23Certificate89H8Core.score96_7, Erdos23Certificate89H8Core.score96_8, Erdos23Certificate89H8Core.score96_9, Erdos23Certificate89H8Core.score96_10, Erdos23Certificate89H8Core.score96_11, Erdos23Certificate89H8Core.score96_12, Erdos23Certificate89H8Core.score96_13, Erdos23Certificate89H8Core.score96_14, Erdos23Certificate89H8Core.score96_15, Erdos23Certificate89H8Core.score96_16, Erdos23Certificate89H8Core.score96_17, Erdos23Certificate89H8Core.score96_18, Erdos23Certificate89H8Core.score96_19, Erdos23Certificate89H8Core.score96_20, Erdos23Certificate89H8Core.score96_21, Erdos23Certificate89H8Core.score96_22, Erdos23Certificate89H8Core.score96_23, Erdos23Certificate89H8Core.score96_24, Erdos23Certificate89H8Core.score96_25, Erdos23Certificate89H8Core.score96_26, Erdos23Certificate89H8Core.score96_27]
  decide +kernel

end Erdos23Certificate89H8
