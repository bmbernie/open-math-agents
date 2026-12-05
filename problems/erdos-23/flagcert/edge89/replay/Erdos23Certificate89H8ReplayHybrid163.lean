import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B163 : Matrix 8 := fromRows 8 #[6, 105, 113, 146, 12, 6, 6, 8]

def tags163_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK163_2 : checkFootprintTags B163 2 tags163_2 = true := by decide +kernel
theorem labelsOK163_2 : checkTagLabels models2 tags163_2 = true := by decide +kernel

def tags163_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [3, 7, 0]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [2, 6, 3]), (1, [3, 7, 2]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [3, 4, 7]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK163_3 : checkFootprintTags B163 3 tags163_3 = true := by decide +kernel
theorem labelsOK163_3 : checkTagLabels models3 tags163_3 = true := by decide +kernel

def tags163_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [2, 0, 6, 3]), (12, [0, 3, 7, 2]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (3, [2, 0, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (3, [3, 4, 7, 0]), (0, [0, 3, 5, 6]), (1, [3, 7, 0, 5]), (1, [3, 7, 0, 6]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [1, 6, 2, 3]), (3, [3, 1, 7, 2]), (13, [2, 5, 1, 4]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (30, [1, 2, 5, 6]), (3, [5, 1, 2, 7]), (3, [6, 1, 2, 7]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (11, [3, 1, 4, 7]), (11, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (13, [1, 3, 7, 6]), (3, [1, 5, 6, 4]), (1, [1, 5, 4, 7]), (1, [1, 6, 4, 7]), (3, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (13, [2, 4, 3, 6]), (13, [3, 4, 2, 7]), (3, [2, 5, 6, 3]), (12, [2, 3, 7, 5]), (12, [2, 3, 7, 6]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (3, [3, 4, 7, 5]), (3, [3, 4, 7, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK163_4 : checkFootprintTags B163 4 tags163_4 = true := by decide +kernel
theorem labelsOK163_4 : checkTagLabels models4 tags163_4 = true := by decide +kernel

def tags163_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [1, 2, 4, 3, 0, 6]), (1260, [3, 0, 2, 4, 1, 7]), (1246, [1, 2, 0, 5, 6, 3]), (3298, [1, 2, 3, 7, 0, 5]), (3298, [1, 2, 3, 7, 0, 6]), (1246, [2, 1, 0, 5, 6, 4]), (94, [2, 1, 0, 5, 4, 7]), (94, [2, 1, 0, 6, 4, 7]), (222, [1, 2, 0, 5, 6, 7]), (1101, [1, 3, 4, 0, 5, 6]), (1109, [1, 3, 4, 7, 0, 5]), (1109, [1, 3, 4, 7, 0, 6]), (1101, [1, 3, 7, 0, 5, 6]), (11, [1, 0, 5, 6, 4, 7]), (1101, [2, 4, 3, 0, 5, 6]), (1110, [2, 3, 4, 7, 0, 5]), (1110, [2, 3, 4, 7, 0, 6]), (1100, [2, 3, 7, 0, 5, 6]), (75, [2, 0, 4, 5, 6, 7]), (3, [3, 4, 7, 0, 5, 6]), (3308, [1, 2, 4, 3, 5, 6]), (1260, [3, 2, 5, 1, 4, 7]), (1260, [3, 2, 6, 1, 4, 7]), (3298, [1, 2, 3, 7, 5, 6]), (94, [2, 1, 5, 6, 4, 7]), (1109, [1, 3, 4, 7, 5, 6]), (1110, [2, 3, 4, 7, 5, 6])]
theorem tagsOK163_6 : checkFootprintTags B163 6 tags163_6 = true := by decide +kernel
theorem labelsOK163_6 : checkTagLabels models6 tags163_6 = true := by decide +kernel


theorem score163_0 : Erdos23Certificate89H8.block0 B163 = (-21796682915108344320000000000000) := by decide +kernel


theorem score163_1 : fastTagged1 B163 tags163_4 + 0 = (-5576568832660573987857614747520) := by decide +kernel


theorem score163_2 : Erdos23Certificate89H8.independentPairScore B163 + (tg3 B163 tags163_6 + 0) = (0) := by decide +kernel


theorem score163_3 : fastTagged4 B163 tags163_4 + 0 = (-3419074183152603591415728593280) := by decide +kernel


theorem score163_4 : taggedBlock4 B163 tags163_6 = (0) := by decide +kernel


theorem score163_5 : Erdos23Certificate89H8.block5 B163 = (1462100525260341120000000000000) := by decide +kernel


theorem score163_6 : taggedBlock6 B163 tags163_6 = (-11508012987201285947075974752000) := by decide +kernel


theorem score163_7 : taggedBlock7 B163 tags163_6 = (0) := by decide +kernel


theorem score163_8 : fastTagged15 B163 tags163_4 + 0 = (-4016565567759875416890143379840) := by decide +kernel


theorem score163_9 : taggedBlock9 B163 tags163_6 = (105703886842752401280000000000000) := by decide +kernel


theorem score163_10 : fastTagged21 B163 tags163_4 + 0 = (-20012345054890701687788458521600) := by decide +kernel


theorem score163_11 : taggedBlock11 B163 tags163_6 = (-12422595512723358515885329536000) := by decide +kernel


theorem score163_12 : taggedBlock12 B163 tags163_6 = (0) := by decide +kernel


theorem score163_13 : memoGram29 B163 tags163_3 + 0 = (-217934632992974915175617289600) := by decide +kernel


theorem score163_14 : fastTagged30 B163 tags163_4 + 0 = (2567538457975086139791628254720) := by decide +kernel


theorem score163_15 : fastTagged31 B163 tags163_4 + 0 = (-645305468587033665584140450560) := by decide +kernel


theorem score163_16 : taggedBlock16 B163 tags163_6 = (-4514700375310039749608114880000) := by decide +kernel


theorem score163_17 : memoGram37 B163 tags163_3 + 0 = (-12447178789648951937287247472000) := by decide +kernel


theorem score163_18 : taggedBlock18 B163 tags163_6 = (2044392835072729680000000000000) := by decide +kernel


theorem score163_19 : fastTagged43 B163 tags163_4 + 0 = (-13476900519918759556175025288960) := by decide +kernel


theorem score163_20 : taggedBlock20 B163 tags163_6 = (-8395128470596855680000000000000) := by decide +kernel


theorem score163_21 : memoGram48 B163 tags163_3 + 0 = (7760306362009677348638794089600) := by decide +kernel


theorem score163_22 : quadFast49 B163 tags163_2 + 0 = (-1196353663996767063194639232000) := by decide +kernel


theorem score163_23 : taggedBlock23 B163 tags163_6 = (0) := by decide +kernel


theorem score163_24 : memoGram51 B163 tags163_2 + 0 = (510652288740604472028350784000) := by decide +kernel


theorem score163_25 : Erdos23Certificate89H8.block25 B163 = (-7966564695818555904000000000000) := by decide +kernel


theorem score163_26 : taggedBlock26 B163 tags163_6 = (0) := by decide +kernel


theorem score163_27 : Erdos23Certificate89H8.compressedBlock27 B163 = (7459033131694710720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked163 : score (Erdos23Enumeration.matrix 8 0x1031b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B163 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B163 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B163 x y = Erdos23Certificate89H8Core.B163 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B163 symmetric Erdos23Certificate89H8Core.tags163_2  Erdos23Certificate89H8Core.tags163_3  Erdos23Certificate89H8Core.tags163_4  Erdos23Certificate89H8Core.tags163_6
    Erdos23Certificate89H8Core.tagsOK163_2 Erdos23Certificate89H8Core.labelsOK163_2 Erdos23Certificate89H8Core.tagsOK163_3 Erdos23Certificate89H8Core.labelsOK163_3 Erdos23Certificate89H8Core.tagsOK163_4 Erdos23Certificate89H8Core.labelsOK163_4 Erdos23Certificate89H8Core.tagsOK163_6 Erdos23Certificate89H8Core.labelsOK163_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score163_0, Erdos23Certificate89H8Core.score163_1, Erdos23Certificate89H8Core.score163_2, Erdos23Certificate89H8Core.score163_3, Erdos23Certificate89H8Core.score163_4, Erdos23Certificate89H8Core.score163_5, Erdos23Certificate89H8Core.score163_6, Erdos23Certificate89H8Core.score163_7, Erdos23Certificate89H8Core.score163_8, Erdos23Certificate89H8Core.score163_9, Erdos23Certificate89H8Core.score163_10, Erdos23Certificate89H8Core.score163_11, Erdos23Certificate89H8Core.score163_12, Erdos23Certificate89H8Core.score163_13, Erdos23Certificate89H8Core.score163_14, Erdos23Certificate89H8Core.score163_15, Erdos23Certificate89H8Core.score163_16, Erdos23Certificate89H8Core.score163_17, Erdos23Certificate89H8Core.score163_18, Erdos23Certificate89H8Core.score163_19, Erdos23Certificate89H8Core.score163_20, Erdos23Certificate89H8Core.score163_21, Erdos23Certificate89H8Core.score163_22, Erdos23Certificate89H8Core.score163_23, Erdos23Certificate89H8Core.score163_24, Erdos23Certificate89H8Core.score163_25, Erdos23Certificate89H8Core.score163_26, Erdos23Certificate89H8Core.score163_27]
  decide +kernel

end Erdos23Certificate89H8

