import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B27 : Matrix 8 := fromRows 8 #[18, 33, 8, 4, 65, 2, 16, 0]

def tags27_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK27_2 : checkFootprintTags B27 2 tags27_2 = true := by decide +kernel
theorem labelsOK27_2 : checkTagLabels models2 tags27_2 = true := by decide +kernel

def tags27_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (3, [4, 0, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (1, [4, 6, 1]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (1, [4, 6, 2]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [4, 6, 3]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (0, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK27_3 : checkFootprintTags B27 3 tags27_3 = true := by decide +kernel
theorem labelsOK27_3 : checkTagLabels models3 tags27_3 = true := by decide +kernel

def tags27_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [1, 0, 5, 2]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [1, 0, 5, 3]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (13, [0, 4, 6, 1]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (1, [2, 3, 0, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (1, [0, 4, 2, 5]), (3, [4, 0, 6, 2]), (1, [0, 4, 2, 7]), (0, [0, 2, 5, 6]), (0, [0, 2, 5, 7]), (0, [0, 2, 6, 7]), (1, [0, 4, 3, 5]), (3, [4, 0, 6, 3]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (3, [4, 0, 6, 5]), (1, [0, 4, 5, 7]), (3, [4, 0, 6, 7]), (0, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (12, [1, 2, 3, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (1, [1, 5, 2, 4]), (1, [4, 6, 1, 2]), (0, [1, 2, 4, 7]), (1, [1, 5, 2, 6]), (1, [1, 5, 2, 7]), (0, [1, 2, 6, 7]), (1, [1, 5, 3, 4]), (1, [4, 6, 1, 3]), (0, [1, 3, 4, 7]), (1, [1, 5, 3, 6]), (1, [1, 5, 3, 7]), (0, [1, 3, 6, 7]), (12, [1, 4, 6, 5]), (1, [1, 5, 4, 7]), (1, [4, 6, 1, 7]), (1, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (12, [2, 4, 6, 3]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (1, [4, 6, 2, 5]), (0, [2, 4, 5, 7]), (1, [4, 6, 2, 7]), (0, [2, 5, 6, 7]), (1, [4, 6, 3, 5]), (0, [3, 4, 5, 7]), (1, [4, 6, 3, 7]), (0, [3, 5, 6, 7]), (1, [4, 6, 5, 7])]
theorem tagsOK27_4 : checkFootprintTags B27 4 tags27_4 = true := by decide +kernel
theorem labelsOK27_4 : checkTagLabels models4 tags27_4 = true := by decide +kernel

def tags27_6 : List (RootTag 8) := [(1185, [0, 1, 2, 3, 5, 4]), (1185, [0, 4, 2, 3, 6, 1]), (76, [0, 2, 3, 1, 4, 7]), (76, [1, 2, 3, 0, 5, 6]), (76, [1, 2, 3, 0, 5, 7]), (12, [0, 2, 3, 1, 6, 7]), (86, [1, 4, 0, 6, 5, 2]), (13, [0, 1, 5, 4, 2, 7]), (13, [0, 4, 6, 1, 2, 7]), (3, [1, 0, 5, 2, 6, 7]), (86, [1, 4, 0, 6, 5, 3]), (13, [0, 1, 5, 4, 3, 7]), (13, [0, 4, 6, 1, 3, 7]), (3, [1, 0, 5, 3, 6, 7]), (86, [1, 4, 0, 6, 5, 7]), (76, [4, 2, 3, 0, 6, 5]), (12, [0, 2, 3, 4, 5, 7]), (76, [4, 2, 3, 0, 6, 7]), (1, [2, 3, 0, 5, 6, 7]), (3, [4, 0, 6, 2, 5, 7]), (3, [4, 0, 6, 3, 5, 7]), (1184, [1, 2, 4, 6, 3, 5]), (12, [1, 2, 3, 5, 4, 7]), (12, [2, 4, 6, 3, 1, 7]), (12, [1, 2, 3, 5, 6, 7]), (12, [1, 4, 6, 5, 2, 7]), (12, [1, 4, 6, 5, 3, 7]), (12, [2, 4, 6, 3, 5, 7])]
theorem tagsOK27_6 : checkFootprintTags B27 6 tags27_6 = true := by decide +kernel
theorem labelsOK27_6 : checkTagLabels models6 tags27_6 = true := by decide +kernel


theorem score27_0 : Erdos23Certificate89H8.block0 B27 = (42563601283046215680000000000000) := by decide +kernel


theorem score27_1 : fastTagged1 B27 tags27_4 + 0 = (-2194557913844485889553111202560) := by decide +kernel


theorem score27_2 : Erdos23Certificate89H8.independentPairScore B27 + (tg3 B27 tags27_6 + 0) = (-5763848275252609961984677728000) := by decide +kernel


theorem score27_3 : fastTagged4 B27 tags27_4 + 0 = (498459839157444928950426979200) := by decide +kernel


theorem score27_4 : taggedBlock4 B27 tags27_6 = (0) := by decide +kernel


theorem score27_5 : Erdos23Certificate89H8.block5 B27 = (0) := by decide +kernel


theorem score27_6 : taggedBlock6 B27 tags27_6 = (53445731459047095558625405632000) := by decide +kernel


theorem score27_7 : taggedBlock7 B27 tags27_6 = (0) := by decide +kernel


theorem score27_8 : fastTagged15 B27 tags27_4 + 0 = (0) := by decide +kernel


theorem score27_9 : taggedBlock9 B27 tags27_6 = (-4890207676867349760000000000000) := by decide +kernel


theorem score27_10 : fastTagged21 B27 tags27_4 + 0 = (-2726470183923018645350231347200) := by decide +kernel


theorem score27_11 : taggedBlock11 B27 tags27_6 = (-31009154712161472000000000000000) := by decide +kernel


theorem score27_12 : taggedBlock12 B27 tags27_6 = (0) := by decide +kernel


theorem score27_13 : fastTagged29 B27 tags27_3 + 0 = (-1477793440620032968651177728000) := by decide +kernel


theorem score27_14 : fastTagged30 B27 tags27_4 + 0 = (-24911625106165682292788943763200) := by decide +kernel


theorem score27_15 : fastTagged31 B27 tags27_4 + 0 = (0) := by decide +kernel


theorem score27_16 : taggedBlock16 B27 tags27_6 = (38286797299761003840000000000000) := by decide +kernel


theorem score27_17 : fastTagged37 B27 tags27_3 + 0 = (-12538005257771499109146320131200) := by decide +kernel


theorem score27_18 : taggedBlock18 B27 tags27_6 = (0) := by decide +kernel


theorem score27_19 : fastTagged43 B27 tags27_4 + 0 = (-27272936662287835456841369114880) := by decide +kernel


theorem score27_20 : taggedBlock20 B27 tags27_6 = (0) := by decide +kernel


theorem score27_21 : fastTagged48 B27 tags27_3 + 0 = (3481167533309798742186121699200) := by decide +kernel


theorem score27_22 : quadFast49 B27 tags27_2 + 0 = (470451529779640769250142560000) := by decide +kernel


theorem score27_23 : taggedBlock23 B27 tags27_6 = (0) := by decide +kernel


theorem score27_24 : fastTagged51 B27 tags27_2 + 0 = (-1273502769635475759014383795200) := by decide +kernel


theorem score27_25 : Erdos23Certificate89H8.block25 B27 = (-37181301075422025984000000000000) := by decide +kernel


theorem score27_26 : taggedBlock26 B27 tags27_6 = (0) := by decide +kernel


theorem score27_27 : Erdos23Certificate89H8.compressedBlock27 B27 = (12352224527467735680000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked27 : score (Erdos23Enumeration.matrix 8 0x80861) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B27 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B27 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B27 x y = Erdos23Certificate89H8Core.B27 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B27 symmetric Erdos23Certificate89H8Core.tags27_2  Erdos23Certificate89H8Core.tags27_3  Erdos23Certificate89H8Core.tags27_4  Erdos23Certificate89H8Core.tags27_6
    Erdos23Certificate89H8Core.tagsOK27_2 Erdos23Certificate89H8Core.labelsOK27_2 Erdos23Certificate89H8Core.tagsOK27_3 Erdos23Certificate89H8Core.labelsOK27_3 Erdos23Certificate89H8Core.tagsOK27_4 Erdos23Certificate89H8Core.labelsOK27_4 Erdos23Certificate89H8Core.tagsOK27_6 Erdos23Certificate89H8Core.labelsOK27_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score27_0, Erdos23Certificate89H8Core.score27_1, Erdos23Certificate89H8Core.score27_2, Erdos23Certificate89H8Core.score27_3, Erdos23Certificate89H8Core.score27_4, Erdos23Certificate89H8Core.score27_5, Erdos23Certificate89H8Core.score27_6, Erdos23Certificate89H8Core.score27_7, Erdos23Certificate89H8Core.score27_8, Erdos23Certificate89H8Core.score27_9, Erdos23Certificate89H8Core.score27_10, Erdos23Certificate89H8Core.score27_11, Erdos23Certificate89H8Core.score27_12, Erdos23Certificate89H8Core.score27_13, Erdos23Certificate89H8Core.score27_14, Erdos23Certificate89H8Core.score27_15, Erdos23Certificate89H8Core.score27_16, Erdos23Certificate89H8Core.score27_17, Erdos23Certificate89H8Core.score27_18, Erdos23Certificate89H8Core.score27_19, Erdos23Certificate89H8Core.score27_20, Erdos23Certificate89H8Core.score27_21, Erdos23Certificate89H8Core.score27_22, Erdos23Certificate89H8Core.score27_23, Erdos23Certificate89H8Core.score27_24, Erdos23Certificate89H8Core.score27_25, Erdos23Certificate89H8Core.score27_26, Erdos23Certificate89H8Core.score27_27]
  decide +kernel

end Erdos23Certificate89H8

