import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B159 : Matrix 8 := fromRows 8 #[6, 105, 113, 18, 12, 6, 6, 0]

def tags159_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK159_2 : checkFootprintTags B159 2 tags159_2 = true := by decide +kernel
theorem labelsOK159_2 : checkTagLabels models2 tags159_2 = true := by decide +kernel

def tags159_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK159_3 : checkFootprintTags B159 3 tags159_3 = true := by decide +kernel
theorem labelsOK159_3 : checkTagLabels models3 tags159_3 = true := by decide +kernel

def tags159_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [2, 0, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (3, [2, 0, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [1, 6, 2, 3]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (30, [1, 2, 5, 6]), (3, [5, 1, 2, 7]), (3, [6, 1, 2, 7]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (3, [1, 5, 6, 4]), (1, [1, 5, 4, 7]), (1, [1, 6, 4, 7]), (3, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (13, [2, 4, 3, 6]), (3, [4, 2, 3, 7]), (3, [2, 5, 6, 3]), (1, [2, 5, 3, 7]), (1, [2, 6, 3, 7]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK159_4 : checkFootprintTags B159 4 tags159_4 = true := by decide +kernel
theorem labelsOK159_4 : checkTagLabels models4 tags159_4 = true := by decide +kernel

def tags159_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [1, 2, 4, 3, 0, 6]), (236, [0, 3, 4, 2, 1, 7]), (1246, [1, 2, 0, 5, 6, 3]), (94, [1, 2, 0, 5, 3, 7]), (94, [1, 2, 0, 6, 3, 7]), (1246, [2, 1, 0, 5, 6, 4]), (94, [2, 1, 0, 5, 4, 7]), (94, [2, 1, 0, 6, 4, 7]), (222, [1, 2, 0, 5, 6, 7]), (1101, [1, 3, 4, 0, 5, 6]), (77, [1, 3, 4, 0, 5, 7]), (77, [1, 3, 4, 0, 6, 7]), (75, [1, 0, 3, 5, 6, 7]), (11, [1, 0, 5, 6, 4, 7]), (1101, [2, 4, 3, 0, 5, 6]), (77, [2, 4, 3, 0, 5, 7]), (77, [2, 4, 3, 0, 6, 7]), (11, [2, 0, 5, 6, 3, 7]), (75, [2, 0, 4, 5, 6, 7]), (1, [3, 4, 0, 5, 6, 7]), (3308, [1, 2, 4, 3, 5, 6]), (236, [1, 2, 4, 3, 5, 7]), (236, [1, 2, 4, 3, 6, 7]), (94, [1, 2, 5, 6, 3, 7]), (94, [2, 1, 5, 6, 4, 7]), (77, [1, 3, 4, 5, 6, 7]), (77, [2, 4, 3, 5, 6, 7])]
theorem tagsOK159_6 : checkFootprintTags B159 6 tags159_6 = true := by decide +kernel
theorem labelsOK159_6 : checkTagLabels models6 tags159_6 = true := by decide +kernel


theorem score159_0 : Erdos23Certificate89H8.block0 B159 = (-8924626075477432320000000000000) := by decide +kernel


theorem score159_1 : fastTagged1 B159 tags159_4 + 0 = (0) := by decide +kernel


theorem score159_2 : Erdos23Certificate89H8.independentPairScore B159 + (tg3 B159 tags159_6 + 0) = (0) := by decide +kernel


theorem score159_3 : fastTagged4 B159 tags159_4 + 0 = (6979130524486568841166330159680) := by decide +kernel


theorem score159_4 : taggedBlock4 B159 tags159_6 = (0) := by decide +kernel


theorem score159_5 : Erdos23Certificate89H8.block5 B159 = (2454632173561962240000000000000) := by decide +kernel


theorem score159_6 : taggedBlock6 B159 tags159_6 = (-18737767201942811686046289984000) := by decide +kernel


theorem score159_7 : taggedBlock7 B159 tags159_6 = (0) := by decide +kernel


theorem score159_8 : fastTagged15 B159 tags159_4 + 0 = (-11137366588297011940670062596480) := by decide +kernel


theorem score159_9 : taggedBlock9 B159 tags159_6 = (-5705050549053816576000000000000) := by decide +kernel


theorem score159_10 : fastTagged21 B159 tags159_4 + 0 = (1696769903563641491230702425600) := by decide +kernel


theorem score159_11 : taggedBlock11 B159 tags159_6 = (-25058367030573233280000000000000) := by decide +kernel


theorem score159_12 : taggedBlock12 B159 tags159_6 = (0) := by decide +kernel


theorem score159_13 : memoGram29 B159 tags159_3 + 0 = (-502670375155816172240607302400) := by decide +kernel


theorem score159_14 : fastTagged30 B159 tags159_4 + 0 = (-19572907667734872569179450287360) := by decide +kernel


theorem score159_15 : fastTagged31 B159 tags159_4 + 0 = (12056128014607990273441832440320) := by decide +kernel


theorem score159_16 : taggedBlock16 B159 tags159_6 = (0) := by decide +kernel


theorem score159_17 : memoGram37 B159 tags159_3 + 0 = (14901059990415175315082826451200) := by decide +kernel


theorem score159_18 : taggedBlock18 B159 tags159_6 = (-1272326220174461760000000000000) := by decide +kernel


theorem score159_19 : fastTagged43 B159 tags159_4 + 0 = (15538766793648933794454828748800) := by decide +kernel


theorem score159_20 : taggedBlock20 B159 tags159_6 = (26953077449101668480000000000000) := by decide +kernel


theorem score159_21 : memoGram48 B159 tags159_3 + 0 = (1477411084283583316392609638400) := by decide +kernel


theorem score159_22 : quadFast49 B159 tags159_2 + 0 = (-665674671878580412957708800000) := by decide +kernel


theorem score159_23 : taggedBlock23 B159 tags159_6 = (0) := by decide +kernel


theorem score159_24 : memoGram51 B159 tags159_2 + 0 = (-1365766814841885386923621305600) := by decide +kernel


theorem score159_25 : Erdos23Certificate89H8.block25 B159 = (1718868613329318528000000000000) := by decide +kernel


theorem score159_26 : taggedBlock26 B159 tags159_6 = (0) := by decide +kernel


theorem score159_27 : Erdos23Certificate89H8.compressedBlock27 B159 = (9038222612961696000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked159 : score (Erdos23Enumeration.matrix 8 0x31b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B159 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B159 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B159 x y = Erdos23Certificate89H8Core.B159 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B159 symmetric Erdos23Certificate89H8Core.tags159_2  Erdos23Certificate89H8Core.tags159_3  Erdos23Certificate89H8Core.tags159_4  Erdos23Certificate89H8Core.tags159_6
    Erdos23Certificate89H8Core.tagsOK159_2 Erdos23Certificate89H8Core.labelsOK159_2 Erdos23Certificate89H8Core.tagsOK159_3 Erdos23Certificate89H8Core.labelsOK159_3 Erdos23Certificate89H8Core.tagsOK159_4 Erdos23Certificate89H8Core.labelsOK159_4 Erdos23Certificate89H8Core.tagsOK159_6 Erdos23Certificate89H8Core.labelsOK159_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score159_0, Erdos23Certificate89H8Core.score159_1, Erdos23Certificate89H8Core.score159_2, Erdos23Certificate89H8Core.score159_3, Erdos23Certificate89H8Core.score159_4, Erdos23Certificate89H8Core.score159_5, Erdos23Certificate89H8Core.score159_6, Erdos23Certificate89H8Core.score159_7, Erdos23Certificate89H8Core.score159_8, Erdos23Certificate89H8Core.score159_9, Erdos23Certificate89H8Core.score159_10, Erdos23Certificate89H8Core.score159_11, Erdos23Certificate89H8Core.score159_12, Erdos23Certificate89H8Core.score159_13, Erdos23Certificate89H8Core.score159_14, Erdos23Certificate89H8Core.score159_15, Erdos23Certificate89H8Core.score159_16, Erdos23Certificate89H8Core.score159_17, Erdos23Certificate89H8Core.score159_18, Erdos23Certificate89H8Core.score159_19, Erdos23Certificate89H8Core.score159_20, Erdos23Certificate89H8Core.score159_21, Erdos23Certificate89H8Core.score159_22, Erdos23Certificate89H8Core.score159_23, Erdos23Certificate89H8Core.score159_24, Erdos23Certificate89H8Core.score159_25, Erdos23Certificate89H8Core.score159_26, Erdos23Certificate89H8Core.score159_27]
  decide +kernel

end Erdos23Certificate89H8

