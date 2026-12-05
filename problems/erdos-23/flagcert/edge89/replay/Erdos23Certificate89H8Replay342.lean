import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B342 : Matrix 8 := fromRows 8 #[198, 57, 57, 70, 6, 6, 9, 1]

def tags342_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK342_2 : checkFootprintTags B342 2 tags342_2 = true := by decide +kernel
theorem labelsOK342_2 : checkTagLabels models2 tags342_2 = true := by decide +kernel

def tags342_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (1, [0, 7, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 7, 4]), (1, [0, 6, 5]), (1, [0, 7, 5]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [3, 6, 4]), (0, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK342_3 : checkFootprintTags B342 3 tags342_3 = true := by decide +kernel
theorem labelsOK342_3 : checkTagLabels models3 tags342_3 = true := by decide +kernel

def tags342_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (13, [0, 1, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (13, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (13, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (13, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 2, 5, 6]), (13, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (1, [0, 7, 3, 4]), (3, [6, 0, 3, 5]), (1, [0, 7, 3, 5]), (13, [0, 6, 3, 7]), (1, [0, 6, 4, 5]), (1, [0, 7, 4, 5]), (3, [0, 6, 7, 4]), (3, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (3, [1, 3, 4, 7]), (13, [1, 3, 6, 5]), (3, [1, 3, 5, 7]), (3, [3, 1, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (3, [2, 3, 4, 7]), (13, [2, 3, 6, 5]), (3, [2, 3, 5, 7]), (3, [3, 2, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 6, 4, 5]), (0, [3, 4, 5, 7]), (1, [3, 6, 4, 7]), (1, [3, 6, 5, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK342_4 : checkFootprintTags B342 4 tags342_4 = true := by decide +kernel
theorem labelsOK342_4 : checkTagLabels models4 tags342_4 = true := by decide +kernel

def tags342_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (3302, [1, 2, 0, 7, 3, 4]), (3576, [0, 3, 5, 1, 2, 6]), (3302, [1, 2, 0, 7, 3, 5]), (1246, [0, 3, 1, 2, 6, 7]), (3302, [1, 2, 0, 6, 4, 5]), (3302, [1, 2, 0, 7, 4, 5]), (1118, [0, 4, 1, 2, 6, 7]), (1118, [0, 5, 1, 2, 6, 7]), (1118, [1, 6, 0, 3, 4, 5]), (1101, [1, 0, 7, 3, 4, 5]), (1197, [0, 1, 3, 6, 4, 7]), (1197, [0, 1, 3, 6, 5, 7]), (1109, [0, 1, 4, 5, 6, 7]), (1118, [2, 6, 0, 3, 4, 5]), (1101, [2, 0, 7, 3, 4, 5]), (1197, [0, 2, 3, 6, 4, 7]), (1197, [0, 2, 3, 6, 5, 7]), (1109, [0, 2, 4, 5, 6, 7]), (13, [0, 6, 3, 7, 4, 5]), (3302, [1, 2, 3, 6, 4, 5]), (222, [1, 2, 3, 4, 5, 7]), (94, [3, 4, 1, 2, 6, 7]), (94, [3, 5, 1, 2, 6, 7]), (30, [1, 2, 4, 5, 6, 7]), (77, [1, 3, 6, 4, 5, 7]), (77, [2, 3, 6, 4, 5, 7])]
theorem tagsOK342_6 : checkFootprintTags B342 6 tags342_6 = true := by decide +kernel
theorem labelsOK342_6 : checkTagLabels models6 tags342_6 = true := by decide +kernel


theorem score342_0 : Erdos23Certificate89H8.block0 B342 = (-34668739754739256320000000000000) := by decide +kernel


theorem score342_1 : fastTagged1 B342 tags342_4 + 0 = (0) := by decide +kernel


theorem score342_2 : Erdos23Certificate89H8.independentPairScore B342 + (tg3 B342 tags342_6 + 0) = (0) := by decide +kernel


theorem score342_3 : fastTagged4 B342 tags342_4 + 0 = (-577023253055121262866484599360) := by decide +kernel


theorem score342_4 : taggedBlock4 B342 tags342_6 = (-17042910452197571191125617280000) := by decide +kernel


theorem score342_5 : Erdos23Certificate89H8.block5 B342 = (-1580901451130897280000000000000) := by decide +kernel


theorem score342_6 : taggedBlock6 B342 tags342_6 = (-5943133405774657931906833920000) := by decide +kernel


theorem score342_7 : taggedBlock7 B342 tags342_6 = (0) := by decide +kernel


theorem score342_8 : fastTagged15 B342 tags342_4 + 0 = (4620565971150665578428854160000) := by decide +kernel


theorem score342_9 : taggedBlock9 B342 tags342_6 = (95800708575747806400000000000000) := by decide +kernel


theorem score342_10 : fastTagged21 B342 tags342_4 + 0 = (10551195053111875732183726801920) := by decide +kernel


theorem score342_11 : taggedBlock11 B342 tags342_6 = (-1082943222486048000000000000000) := by decide +kernel


theorem score342_12 : taggedBlock12 B342 tags342_6 = (13842831796633445760000000000000) := by decide +kernel


theorem score342_13 : fastTagged29 B342 tags342_3 + 0 = (-2946701853071215735511469484800) := by decide +kernel


theorem score342_14 : fastTagged30 B342 tags342_4 + 0 = (1625639195149380790187165280000) := by decide +kernel


theorem score342_15 : fastTagged31 B342 tags342_4 + 0 = (-7385969588783994998650651633920) := by decide +kernel


theorem score342_16 : taggedBlock16 B342 tags342_6 = (-630653012796668400000000000000) := by decide +kernel


theorem score342_17 : fastTagged37 B342 tags342_3 + 0 = (-21742243418625933201085746489600) := by decide +kernel


theorem score342_18 : taggedBlock18 B342 tags342_6 = (0) := by decide +kernel


theorem score342_19 : fastTagged43 B342 tags342_4 + 0 = (-14233169113129093512488754309120) := by decide +kernel


theorem score342_20 : taggedBlock20 B342 tags342_6 = (6820810766428317120000000000000) := by decide +kernel


theorem score342_21 : fastTagged48 B342 tags342_3 + 0 = (-550557097310313905506053004800) := by decide +kernel


theorem score342_22 : fastTagged49 B342 tags342_2 + 0 = (-216850255698989426747321088000) := by decide +kernel


theorem score342_23 : taggedBlock23 B342 tags342_6 = (-4519835225166159360000000000000) := by decide +kernel


theorem score342_24 : fastTagged51 B342 tags342_2 + 0 = (-3650874103963464325063252012800) := by decide +kernel


theorem score342_25 : Erdos23Certificate89H8.block25 B342 = (-15266752459123068288000000000000) := by decide +kernel


theorem score342_26 : taggedBlock26 B342 tags342_6 = (0) := by decide +kernel


theorem score342_27 : Erdos23Certificate89H8.compressedBlock27 B342 = (-1353004022846931840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked342 : score (Erdos23Enumeration.matrix 8 0x2499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B342 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B342 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B342 x y = Erdos23Certificate89H8Core.B342 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B342 symmetric Erdos23Certificate89H8Core.tags342_2  Erdos23Certificate89H8Core.tags342_3  Erdos23Certificate89H8Core.tags342_4  Erdos23Certificate89H8Core.tags342_6
    Erdos23Certificate89H8Core.tagsOK342_2 Erdos23Certificate89H8Core.labelsOK342_2 Erdos23Certificate89H8Core.tagsOK342_3 Erdos23Certificate89H8Core.labelsOK342_3 Erdos23Certificate89H8Core.tagsOK342_4 Erdos23Certificate89H8Core.labelsOK342_4 Erdos23Certificate89H8Core.tagsOK342_6 Erdos23Certificate89H8Core.labelsOK342_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score342_0, Erdos23Certificate89H8Core.score342_1, Erdos23Certificate89H8Core.score342_2, Erdos23Certificate89H8Core.score342_3, Erdos23Certificate89H8Core.score342_4, Erdos23Certificate89H8Core.score342_5, Erdos23Certificate89H8Core.score342_6, Erdos23Certificate89H8Core.score342_7, Erdos23Certificate89H8Core.score342_8, Erdos23Certificate89H8Core.score342_9, Erdos23Certificate89H8Core.score342_10, Erdos23Certificate89H8Core.score342_11, Erdos23Certificate89H8Core.score342_12, Erdos23Certificate89H8Core.score342_13, Erdos23Certificate89H8Core.score342_14, Erdos23Certificate89H8Core.score342_15, Erdos23Certificate89H8Core.score342_16, Erdos23Certificate89H8Core.score342_17, Erdos23Certificate89H8Core.score342_18, Erdos23Certificate89H8Core.score342_19, Erdos23Certificate89H8Core.score342_20, Erdos23Certificate89H8Core.score342_21, Erdos23Certificate89H8Core.score342_22, Erdos23Certificate89H8Core.score342_23, Erdos23Certificate89H8Core.score342_24, Erdos23Certificate89H8Core.score342_25, Erdos23Certificate89H8Core.score342_26, Erdos23Certificate89H8Core.score342_27]
  decide +kernel

end Erdos23Certificate89H8
