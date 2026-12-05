import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B78 : Matrix 8 := fromRows 8 #[6, 9, 17, 34, 68, 72, 48, 0]

def tags78_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK78_2 : checkFootprintTags B78 2 tags78_2 = true := by decide +kernel
theorem labelsOK78_2 : checkTagLabels models2 tags78_2 = true := by decide +kernel

def tags78_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [4, 6, 0]), (0, [0, 4, 7]), (1, [5, 6, 0]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [4, 6, 1]), (0, [1, 4, 7]), (1, [5, 6, 1]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (3, [5, 3, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (3, [6, 4, 5]), (0, [4, 5, 7]), (1, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK78_3 : checkFootprintTags B78 3 tags78_3 = true := by decide +kernel
theorem labelsOK78_3 : checkTagLabels models3 tags78_3 = true := by decide +kernel

def tags78_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (1, [0, 1, 4, 5]), (12, [0, 4, 6, 1]), (1, [0, 1, 4, 7]), (12, [0, 5, 6, 1]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (3, [2, 0, 4, 5]), (13, [2, 4, 6, 0]), (3, [2, 0, 4, 7]), (12, [0, 5, 6, 2]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (1, [3, 5, 0, 4]), (1, [4, 6, 0, 3]), (0, [0, 3, 4, 7]), (3, [5, 3, 6, 0]), (1, [3, 5, 0, 7]), (0, [0, 3, 6, 7]), (3, [6, 4, 5, 0]), (0, [0, 4, 5, 7]), (1, [4, 6, 0, 7]), (1, [5, 6, 0, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (3, [4, 2, 6, 1]), (1, [2, 4, 1, 7]), (1, [5, 6, 1, 2]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 5, 4]), (12, [1, 4, 6, 3]), (1, [1, 3, 4, 7]), (13, [3, 5, 6, 1]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (3, [6, 4, 5, 1]), (0, [1, 4, 5, 7]), (1, [4, 6, 1, 7]), (1, [5, 6, 1, 7]), (12, [2, 3, 5, 4]), (3, [4, 2, 6, 3]), (1, [2, 4, 3, 7]), (3, [5, 3, 6, 2]), (1, [3, 5, 2, 7]), (0, [2, 3, 6, 7]), (13, [4, 6, 5, 2]), (1, [2, 4, 5, 7]), (3, [4, 2, 6, 7]), (1, [5, 6, 2, 7]), (13, [5, 6, 4, 3]), (1, [3, 5, 4, 7]), (1, [4, 6, 3, 7]), (3, [5, 3, 6, 7]), (3, [6, 4, 5, 7])]
theorem tagsOK78_4 : checkFootprintTags B78 4 tags78_4 = true := by decide +kernel
theorem labelsOK78_4 : checkTagLabels models4 tags78_4 = true := by decide +kernel

def tags78_6 : List (RootTag 8) := [(1196, [2, 3, 1, 0, 5, 4]), (1196, [1, 4, 2, 0, 6, 3]), (86, [1, 2, 0, 4, 3, 7]), (1196, [0, 5, 3, 1, 6, 2]), (86, [0, 3, 1, 5, 2, 7]), (13, [0, 1, 3, 2, 6, 7]), (1196, [0, 6, 4, 2, 5, 1]), (13, [0, 2, 4, 1, 5, 7]), (86, [0, 4, 2, 6, 1, 7]), (76, [0, 5, 6, 1, 2, 7]), (1196, [1, 6, 5, 3, 4, 0]), (13, [1, 3, 5, 0, 4, 7]), (76, [1, 4, 6, 0, 3, 7]), (86, [1, 5, 3, 6, 0, 7]), (76, [6, 0, 1, 4, 5, 7]), (1196, [2, 5, 6, 4, 3, 0]), (76, [2, 3, 5, 0, 4, 7]), (13, [2, 4, 6, 0, 3, 7]), (76, [5, 0, 2, 3, 6, 7]), (86, [2, 6, 4, 5, 0, 7]), (13, [5, 6, 4, 3, 0, 7]), (1196, [3, 4, 6, 5, 2, 1]), (76, [3, 2, 4, 1, 5, 7]), (76, [4, 1, 3, 2, 6, 7]), (13, [3, 5, 6, 1, 2, 7]), (13, [4, 6, 5, 2, 1, 7]), (86, [3, 6, 5, 4, 1, 7]), (86, [4, 5, 6, 3, 2, 7])]
theorem tagsOK78_6 : checkFootprintTags B78 6 tags78_6 = true := by decide +kernel
theorem labelsOK78_6 : checkTagLabels models6 tags78_6 = true := by decide +kernel


theorem score78_0 : Erdos23Certificate89H8.block0 B78 = (16819487603784391680000000000000) := by decide +kernel


theorem score78_1 : fastTagged1 B78 tags78_4 + 0 = (24581907246216466510903529907840) := by decide +kernel


theorem score78_2 : Erdos23Certificate89H8.independentPairScore B78 + (tg3 B78 tags78_6 + 0) = (0) := by decide +kernel


theorem score78_3 : fastTagged4 B78 tags78_4 + 0 = (2667915594424865485575986274240) := by decide +kernel


theorem score78_4 : taggedBlock4 B78 tags78_6 = (0) := by decide +kernel


theorem score78_5 : Erdos23Certificate89H8.block5 B78 = (0) := by decide +kernel


theorem score78_6 : taggedBlock6 B78 tags78_6 = (0) := by decide +kernel


theorem score78_7 : taggedBlock7 B78 tags78_6 = (0) := by decide +kernel


theorem score78_8 : fastTagged15 B78 tags78_4 + 0 = (0) := by decide +kernel


theorem score78_9 : taggedBlock9 B78 tags78_6 = (11863540284142821120000000000000) := by decide +kernel


theorem score78_10 : fastTagged21 B78 tags78_4 + 0 = (8118092683833435699096146181120) := by decide +kernel


theorem score78_11 : taggedBlock11 B78 tags78_6 = (0) := by decide +kernel


theorem score78_12 : taggedBlock12 B78 tags78_6 = (11562048961985210838900591456000) := by decide +kernel


theorem score78_13 : fastTagged29 B78 tags78_3 + 0 = (-5218689473036817791124704947200) := by decide +kernel


theorem score78_14 : fastTagged30 B78 tags78_4 + 0 = (-17536817746156188326472233879040) := by decide +kernel


theorem score78_15 : fastTagged31 B78 tags78_4 + 0 = (0) := by decide +kernel


theorem score78_16 : taggedBlock16 B78 tags78_6 = (-29757049301751045120000000000000) := by decide +kernel


theorem score78_17 : fastTagged37 B78 tags78_3 + 0 = (14954768187134184909518274748800) := by decide +kernel


theorem score78_18 : taggedBlock18 B78 tags78_6 = (0) := by decide +kernel


theorem score78_19 : fastTagged43 B78 tags78_4 + 0 = (-36654113130684497815426620422400) := by decide +kernel


theorem score78_20 : taggedBlock20 B78 tags78_6 = (0) := by decide +kernel


theorem score78_21 : fastTagged48 B78 tags78_3 + 0 = (1416576942125459648098707542400) := by decide +kernel


theorem score78_22 : quadFast49 B78 tags78_2 + 0 = (4637796409281818780111268000000) := by decide +kernel


theorem score78_23 : taggedBlock23 B78 tags78_6 = (0) := by decide +kernel


theorem score78_24 : fastTagged51 B78 tags78_2 + 0 = (-5490079402845499510521255552000) := by decide +kernel


theorem score78_25 : Erdos23Certificate89H8.block25 B78 = (-1773545995977186816000000000000) := by decide +kernel


theorem score78_26 : taggedBlock26 B78 tags78_6 = (0) := by decide +kernel


theorem score78_27 : Erdos23Certificate89H8.compressedBlock27 B78 = (-319248140222309760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked78 : score (Erdos23Enumeration.matrix 8 0x182113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B78 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B78 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B78 x y = Erdos23Certificate89H8Core.B78 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B78 symmetric Erdos23Certificate89H8Core.tags78_2  Erdos23Certificate89H8Core.tags78_3  Erdos23Certificate89H8Core.tags78_4  Erdos23Certificate89H8Core.tags78_6
    Erdos23Certificate89H8Core.tagsOK78_2 Erdos23Certificate89H8Core.labelsOK78_2 Erdos23Certificate89H8Core.tagsOK78_3 Erdos23Certificate89H8Core.labelsOK78_3 Erdos23Certificate89H8Core.tagsOK78_4 Erdos23Certificate89H8Core.labelsOK78_4 Erdos23Certificate89H8Core.tagsOK78_6 Erdos23Certificate89H8Core.labelsOK78_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score78_0, Erdos23Certificate89H8Core.score78_1, Erdos23Certificate89H8Core.score78_2, Erdos23Certificate89H8Core.score78_3, Erdos23Certificate89H8Core.score78_4, Erdos23Certificate89H8Core.score78_5, Erdos23Certificate89H8Core.score78_6, Erdos23Certificate89H8Core.score78_7, Erdos23Certificate89H8Core.score78_8, Erdos23Certificate89H8Core.score78_9, Erdos23Certificate89H8Core.score78_10, Erdos23Certificate89H8Core.score78_11, Erdos23Certificate89H8Core.score78_12, Erdos23Certificate89H8Core.score78_13, Erdos23Certificate89H8Core.score78_14, Erdos23Certificate89H8Core.score78_15, Erdos23Certificate89H8Core.score78_16, Erdos23Certificate89H8Core.score78_17, Erdos23Certificate89H8Core.score78_18, Erdos23Certificate89H8Core.score78_19, Erdos23Certificate89H8Core.score78_20, Erdos23Certificate89H8Core.score78_21, Erdos23Certificate89H8Core.score78_22, Erdos23Certificate89H8Core.score78_23, Erdos23Certificate89H8Core.score78_24, Erdos23Certificate89H8Core.score78_25, Erdos23Certificate89H8Core.score78_26, Erdos23Certificate89H8Core.score78_27]
  decide +kernel

end Erdos23Certificate89H8

