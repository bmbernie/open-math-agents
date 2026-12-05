import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B179 : Matrix 8 := fromRows 8 #[70, 41, 49, 210, 12, 134, 9, 40]

def tags179_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK179_2 : checkFootprintTags B179 2 tags179_2 = true := by decide +kernel
theorem labelsOK179_2 : checkTagLabels models2 tags179_2 = true := by decide +kernel

def tags179_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (3, [6, 0, 3]), (1, [3, 7, 0]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (1, [5, 7, 0]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (3, [3, 1, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [3, 6, 2]), (1, [3, 7, 2]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (3, [5, 2, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (3, [3, 4, 7]), (1, [3, 6, 5]), (3, [7, 3, 5]), (3, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK179_3 : checkFootprintTags B179 3 tags179_3 = true := by decide +kernel
theorem labelsOK179_3 : checkTagLabels models3 tags179_3 = true := by decide +kernel

def tags179_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (13, [1, 3, 7, 0]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (13, [1, 5, 7, 0]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [0, 6, 3, 2]), (12, [0, 3, 7, 2]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (13, [2, 5, 7, 0]), (3, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (13, [3, 6, 0, 4]), (3, [3, 4, 7, 0]), (3, [6, 0, 3, 5]), (3, [7, 3, 5, 0]), (13, [3, 6, 0, 7]), (1, [0, 6, 4, 5]), (1, [5, 7, 0, 4]), (1, [0, 6, 4, 7]), (12, [0, 5, 7, 6]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (3, [3, 1, 6, 2]), (3, [3, 1, 7, 2]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (11, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (11, [3, 1, 4, 7]), (13, [1, 3, 6, 5]), (30, [1, 7, 3, 5]), (11, [3, 1, 6, 7]), (1, [1, 5, 4, 6]), (3, [5, 1, 7, 4]), (0, [1, 4, 6, 7]), (3, [5, 1, 7, 6]), (13, [2, 4, 3, 5]), (13, [3, 4, 2, 6]), (13, [3, 4, 2, 7]), (12, [2, 3, 6, 5]), (13, [5, 7, 3, 2]), (3, [3, 6, 7, 2]), (3, [2, 4, 5, 6]), (13, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (3, [5, 2, 7, 6]), (3, [3, 4, 6, 5]), (13, [3, 7, 5, 4]), (11, [3, 4, 6, 7]), (13, [3, 7, 5, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK179_4 : checkFootprintTags B179 4 tags179_4 = true := by decide +kernel
theorem labelsOK179_4 : checkTagLabels models4 tags179_4 = true := by decide +kernel

def tags179_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [0, 3, 4, 2, 1, 6]), (1260, [3, 0, 2, 4, 1, 7]), (3448, [0, 3, 5, 1, 2, 6]), (3448, [1, 2, 7, 5, 3, 0]), (1182, [0, 3, 1, 6, 7, 2]), (1197, [0, 2, 5, 1, 4, 6]), (1197, [2, 5, 1, 0, 7, 4]), (77, [0, 2, 4, 1, 6, 7]), (1182, [0, 5, 1, 2, 7, 6]), (1197, [1, 3, 6, 0, 4, 5]), (1197, [1, 3, 7, 5, 4, 0]), (1118, [3, 0, 1, 6, 4, 7]), (3448, [1, 6, 7, 3, 5, 0]), (86, [0, 5, 1, 7, 6, 4]), (1260, [2, 3, 6, 0, 4, 5]), (1260, [2, 3, 7, 5, 4, 0]), (1260, [3, 0, 2, 4, 6, 7]), (3440, [0, 3, 5, 7, 2, 6]), (1187, [2, 0, 5, 7, 6, 4]), (1187, [3, 6, 7, 5, 0, 4]), (1260, [3, 2, 5, 1, 4, 6]), (3308, [3, 5, 2, 4, 1, 7]), (1101, [3, 4, 2, 1, 6, 7]), (1182, [3, 5, 1, 7, 2, 6]), (77, [5, 2, 4, 1, 7, 6]), (1118, [3, 5, 1, 7, 4, 6]), (1260, [3, 2, 5, 7, 4, 6])]
theorem tagsOK179_6 : checkFootprintTags B179 6 tags179_6 = true := by decide +kernel
theorem labelsOK179_6 : checkTagLabels models6 tags179_6 = true := by decide +kernel


theorem score179_0 : Erdos23Certificate89H8.block0 B179 = (-34668739754739256320000000000000) := by decide +kernel


theorem score179_1 : fastTagged1 B179 tags179_4 + 0 = (-4151534217385319082797211976320) := by decide +kernel


theorem score179_2 : Erdos23Certificate89H8.independentPairScore B179 + (tg3 B179 tags179_6 + 0) = (0) := by decide +kernel


theorem score179_3 : fastTagged4 B179 tags179_4 + 0 = (-86732026748979084032544821760) := by decide +kernel


theorem score179_4 : taggedBlock4 B179 tags179_6 = (0) := by decide +kernel


theorem score179_5 : Erdos23Certificate89H8.block5 B179 = (14263154637621120000000000000) := by decide +kernel


theorem score179_6 : taggedBlock6 B179 tags179_6 = (81425625884234319134935547136000) := by decide +kernel


theorem score179_7 : taggedBlock7 B179 tags179_6 = (-2452264180809496565427847008000) := by decide +kernel


theorem score179_8 : fastTagged15 B179 tags179_4 + 0 = (-10386403738374673246000781445120) := by decide +kernel


theorem score179_9 : taggedBlock9 B179 tags179_6 = (20968891681139740800000000000000) := by decide +kernel


theorem score179_10 : fastTagged21 B179 tags179_4 + 0 = (3485530848753893451176547886080) := by decide +kernel


theorem score179_11 : taggedBlock11 B179 tags179_6 = (0) := by decide +kernel


theorem score179_12 : taggedBlock12 B179 tags179_6 = (0) := by decide +kernel


theorem score179_13 : memoGram29 B179 tags179_3 + 0 = (-1820249080824388798374443452800) := by decide +kernel


theorem score179_14 : fastTagged30 B179 tags179_4 + 0 = (-3515944880176406310943911363840) := by decide +kernel


theorem score179_15 : fastTagged31 B179 tags179_4 + 0 = (-8549459831185369165273136782080) := by decide +kernel


theorem score179_16 : taggedBlock16 B179 tags179_6 = (-821422706074850880000000000000) := by decide +kernel


theorem score179_17 : memoGram37 B179 tags179_3 + 0 = (-287452734756728667158663769600) := by decide +kernel


theorem score179_18 : taggedBlock18 B179 tags179_6 = (-10403973474281069760000000000000) := by decide +kernel


theorem score179_19 : fastTagged43 B179 tags179_4 + 0 = (3087635645168012205226264757760) := by decide +kernel


theorem score179_20 : taggedBlock20 B179 tags179_6 = (-5410313904208752000000000000000) := by decide +kernel


theorem score179_21 : memoGram48 B179 tags179_3 + 0 = (-234342503257680645256670841600) := by decide +kernel


theorem score179_22 : quadFast49 B179 tags179_2 + 0 = (-3709388055157691972411519712000) := by decide +kernel


theorem score179_23 : taggedBlock23 B179 tags179_6 = (-2259917612583079680000000000000) := by decide +kernel


theorem score179_24 : memoGram51 B179 tags179_2 + 0 = (969162739979637518347994438400) := by decide +kernel


theorem score179_25 : Erdos23Certificate89H8.block25 B179 = (-7352302082498980992000000000000) := by decide +kernel


theorem score179_26 : taggedBlock26 B179 tags179_6 = (0) := by decide +kernel


theorem score179_27 : Erdos23Certificate89H8.compressedBlock27 B179 = (-13961319676586029440000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked179 : score (Erdos23Enumeration.matrix 8 0x5049b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B179 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B179 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B179 x y = Erdos23Certificate89H8Core.B179 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B179 symmetric Erdos23Certificate89H8Core.tags179_2  Erdos23Certificate89H8Core.tags179_3  Erdos23Certificate89H8Core.tags179_4  Erdos23Certificate89H8Core.tags179_6
    Erdos23Certificate89H8Core.tagsOK179_2 Erdos23Certificate89H8Core.labelsOK179_2 Erdos23Certificate89H8Core.tagsOK179_3 Erdos23Certificate89H8Core.labelsOK179_3 Erdos23Certificate89H8Core.tagsOK179_4 Erdos23Certificate89H8Core.labelsOK179_4 Erdos23Certificate89H8Core.tagsOK179_6 Erdos23Certificate89H8Core.labelsOK179_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score179_0, Erdos23Certificate89H8Core.score179_1, Erdos23Certificate89H8Core.score179_2, Erdos23Certificate89H8Core.score179_3, Erdos23Certificate89H8Core.score179_4, Erdos23Certificate89H8Core.score179_5, Erdos23Certificate89H8Core.score179_6, Erdos23Certificate89H8Core.score179_7, Erdos23Certificate89H8Core.score179_8, Erdos23Certificate89H8Core.score179_9, Erdos23Certificate89H8Core.score179_10, Erdos23Certificate89H8Core.score179_11, Erdos23Certificate89H8Core.score179_12, Erdos23Certificate89H8Core.score179_13, Erdos23Certificate89H8Core.score179_14, Erdos23Certificate89H8Core.score179_15, Erdos23Certificate89H8Core.score179_16, Erdos23Certificate89H8Core.score179_17, Erdos23Certificate89H8Core.score179_18, Erdos23Certificate89H8Core.score179_19, Erdos23Certificate89H8Core.score179_20, Erdos23Certificate89H8Core.score179_21, Erdos23Certificate89H8Core.score179_22, Erdos23Certificate89H8Core.score179_23, Erdos23Certificate89H8Core.score179_24, Erdos23Certificate89H8Core.score179_25, Erdos23Certificate89H8Core.score179_26, Erdos23Certificate89H8Core.score179_27]
  decide +kernel

end Erdos23Certificate89H8

