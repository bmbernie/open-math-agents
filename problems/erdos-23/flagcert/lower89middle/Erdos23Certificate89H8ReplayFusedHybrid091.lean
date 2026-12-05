import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B91 : Matrix 8 := fromRows 8 #[70, 9, 17, 34, 36, 152, 129, 96]

def tags91_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK91_2 : checkFootprintTags B91 2 tags91_2 = true := by decide +kernel
theorem labelsOK91_2 : checkTagLabels models2 tags91_2 = true := by decide +kernel

def tags91_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [4, 5, 0]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (1, [5, 7, 0]), (3, [6, 0, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (1, [6, 7, 1]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (1, [6, 7, 2]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (3, [5, 4, 7]), (1, [6, 7, 4]), (3, [7, 5, 6])]
theorem tagsOK91_3 : checkFootprintTags B91 3 tags91_3 = true := by decide +kernel
theorem labelsOK91_3 : checkTagLabels models3 tags91_3 = true := by decide +kernel

def tags91_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (3, [0, 1, 6, 5]), (12, [0, 5, 7, 1]), (13, [0, 6, 7, 1]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 6, 5]), (12, [0, 5, 7, 2]), (13, [0, 6, 7, 2]), (3, [5, 3, 4, 0]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (12, [0, 3, 5, 6]), (3, [5, 3, 7, 0]), (3, [6, 0, 7, 3]), (12, [0, 4, 5, 6]), (3, [5, 4, 7, 0]), (3, [6, 0, 7, 4]), (13, [6, 7, 5, 0]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (1, [6, 7, 1, 2]), (13, [3, 5, 4, 1]), (1, [1, 3, 4, 6]), (1, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [3, 5, 7, 1]), (12, [1, 6, 7, 3]), (1, [4, 5, 1, 6]), (3, [5, 4, 7, 1]), (1, [6, 7, 1, 4]), (3, [7, 5, 6, 1]), (13, [4, 5, 3, 2]), (1, [2, 4, 3, 6]), (1, [2, 4, 3, 7]), (1, [3, 5, 2, 6]), (3, [5, 3, 7, 2]), (1, [6, 7, 2, 3]), (3, [4, 2, 5, 6]), (13, [4, 5, 7, 2]), (12, [2, 6, 7, 4]), (3, [7, 5, 6, 2]), (3, [5, 3, 4, 6]), (11, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (13, [5, 7, 6, 3]), (13, [5, 7, 6, 4])]
theorem tagsOK91_4 : checkFootprintTags B91 4 tags91_4 = true := by decide +kernel
theorem labelsOK91_4 : checkTagLabels models4 tags91_4 = true := by decide +kernel

def tags91_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1187, [0, 1, 2, 4, 3, 6]), (86, [1, 2, 0, 4, 3, 7]), (1110, [0, 3, 1, 5, 2, 6]), (1196, [0, 5, 3, 1, 7, 2]), (1187, [0, 1, 6, 7, 3, 2]), (1110, [0, 4, 2, 5, 1, 6]), (1196, [0, 5, 4, 2, 7, 1]), (1187, [0, 2, 6, 7, 4, 1]), (1110, [0, 7, 6, 5, 1, 2]), (1196, [0, 5, 3, 1, 4, 6]), (1110, [5, 1, 3, 0, 4, 7]), (86, [1, 6, 0, 7, 3, 4]), (3440, [0, 3, 7, 5, 6, 1]), (1196, [0, 5, 7, 6, 4, 1]), (1196, [0, 5, 4, 2, 3, 6]), (1110, [5, 2, 4, 0, 3, 7]), (86, [2, 6, 0, 7, 4, 3]), (1196, [0, 5, 7, 6, 3, 2]), (3440, [0, 4, 7, 5, 6, 2]), (1110, [5, 6, 7, 0, 3, 4]), (86, [3, 4, 5, 2, 1, 6]), (1187, [5, 3, 4, 2, 1, 7]), (1184, [1, 2, 6, 7, 4, 3]), (86, [3, 7, 5, 6, 1, 2]), (86, [4, 7, 5, 6, 2, 1]), (1187, [5, 3, 7, 6, 1, 4]), (1187, [5, 4, 7, 6, 2, 3])]
theorem tagsOK91_6 : checkFootprintTags B91 6 tags91_6 = true := by decide +kernel
theorem labelsOK91_6 : checkTagLabels models6 tags91_6 = true := by decide +kernel


theorem score91_0 : Erdos23Certificate89H8.block0 B91 = (-8924626075477432320000000000000) := by decide +kernel


theorem score91_1 : fastTagged1 B91 tags91_4 + 0 = (-44720595583982517116421642378240) := by decide +kernel


theorem score91_2 : Erdos23Certificate89H8.independentPairScore B91 + (tg3 B91 tags91_6 + 0) = (-4312323246416264950050401760000) := by decide +kernel


theorem score91_3 : fastTagged4 B91 tags91_4 + 0 = (61795780812561066910394152320) := by decide +kernel


theorem score91_4 : taggedBlock4 B91 tags91_6 = (0) := by decide +kernel


theorem score91_5 : Erdos23Certificate89H8.block5 B91 = (-85578927825726720000000000000) := by decide +kernel


theorem score91_6 : taggedBlock6 B91 tags91_6 = (0) := by decide +kernel


theorem score91_7 : taggedBlock7 B91 tags91_6 = (73743958053523493920753829568000) := by decide +kernel


theorem score91_8 : fastTagged15 B91 tags91_4 + 0 = (0) := by decide +kernel


theorem score91_9 : taggedBlock9 B91 tags91_6 = (-781656091807409280000000000000) := by decide +kernel


theorem score91_10 : fastTagged21 B91 tags91_4 + 0 = (10649735849084123528575690199040) := by decide +kernel


theorem score91_11 : taggedBlock11 B91 tags91_6 = (0) := by decide +kernel


theorem score91_12 : taggedBlock12 B91 tags91_6 = (12586073462967559195954760832000) := by decide +kernel


theorem score91_13 : memoGram29 B91 tags91_3 + 0 = (9298220979849415389308736403200) := by decide +kernel


theorem score91_14 : fusedGram30 B91 tags91_4 + 0 = (-25138186197652353746079871810560) := by decide +kernel


theorem score91_15 : fastTagged31 B91 tags91_4 + 0 = (3415768081276704226247341601280) := by decide +kernel


theorem score91_16 : taggedBlock16 B91 tags91_6 = (0) := by decide +kernel


theorem score91_17 : memoGram37 B91 tags91_3 + 0 = (-33695766045300144491934023980800) := by decide +kernel


theorem score91_18 : taggedBlock18 B91 tags91_6 = (17338361212823777280000000000000) := by decide +kernel


theorem score91_19 : fastTagged43 B91 tags91_4 + 0 = (4825382272275955686404043640320) := by decide +kernel


theorem score91_20 : taggedBlock20 B91 tags91_6 = (0) := by decide +kernel


theorem score91_21 : memoGram48 B91 tags91_3 + 0 = (-8659868882604235694896582022400) := by decide +kernel


theorem score91_22 : quadFast49 B91 tags91_2 + 0 = (-4859637368363573586289950528000) := by decide +kernel


theorem score91_23 : taggedBlock23 B91 tags91_6 = (0) := by decide +kernel


theorem score91_24 : memoGram51 B91 tags91_2 + 0 = (-3201482195084209930535404224000) := by decide +kernel


theorem score91_25 : Erdos23Certificate89H8.block25 B91 = (525212788878328320000000000000) := by decide +kernel


theorem score91_26 : taggedBlock26 B91 tags91_6 = (0) := by decide +kernel


theorem score91_27 : Erdos23Certificate89H8.compressedBlock27 B91 = (1839477379376165760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked91 : score (Erdos23Enumeration.matrix 8 0xc00e113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B91 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B91 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B91 x y = Erdos23Certificate89H8Core.B91 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B91 symmetric Erdos23Certificate89H8Core.tags91_2  Erdos23Certificate89H8Core.tags91_3  Erdos23Certificate89H8Core.tags91_4  Erdos23Certificate89H8Core.tags91_6
    Erdos23Certificate89H8Core.tagsOK91_2 Erdos23Certificate89H8Core.labelsOK91_2 Erdos23Certificate89H8Core.tagsOK91_3 Erdos23Certificate89H8Core.labelsOK91_3 Erdos23Certificate89H8Core.tagsOK91_4 Erdos23Certificate89H8Core.labelsOK91_4 Erdos23Certificate89H8Core.tagsOK91_6 Erdos23Certificate89H8Core.labelsOK91_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score91_0, Erdos23Certificate89H8Core.score91_1, Erdos23Certificate89H8Core.score91_2, Erdos23Certificate89H8Core.score91_3, Erdos23Certificate89H8Core.score91_4, Erdos23Certificate89H8Core.score91_5, Erdos23Certificate89H8Core.score91_6, Erdos23Certificate89H8Core.score91_7, Erdos23Certificate89H8Core.score91_8, Erdos23Certificate89H8Core.score91_9, Erdos23Certificate89H8Core.score91_10, Erdos23Certificate89H8Core.score91_11, Erdos23Certificate89H8Core.score91_12, Erdos23Certificate89H8Core.score91_13, Erdos23Certificate89H8Core.score91_14, Erdos23Certificate89H8Core.score91_15, Erdos23Certificate89H8Core.score91_16, Erdos23Certificate89H8Core.score91_17, Erdos23Certificate89H8Core.score91_18, Erdos23Certificate89H8Core.score91_19, Erdos23Certificate89H8Core.score91_20, Erdos23Certificate89H8Core.score91_21, Erdos23Certificate89H8Core.score91_22, Erdos23Certificate89H8Core.score91_23, Erdos23Certificate89H8Core.score91_24, Erdos23Certificate89H8Core.score91_25, Erdos23Certificate89H8Core.score91_26, Erdos23Certificate89H8Core.score91_27]
  decide +kernel

end Erdos23Certificate89H8
