import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B376 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 70, 73, 48, 0]

def tags376_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK376_2 : checkFootprintTags B376 2 tags376_2 = true := by decide +kernel
theorem labelsOK376_2 : checkTagLabels models2 tags376_2 = true := by decide +kernel

def tags376_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [4, 6, 0]), (0, [0, 4, 7]), (3, [5, 0, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (1, [5, 6, 1]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (3, [5, 3, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (3, [6, 4, 5]), (0, [4, 5, 7]), (1, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK376_3 : checkFootprintTags B376 3 tags376_3 = true := by decide +kernel
theorem labelsOK376_3 : checkTagLabels models3 tags376_3 = true := by decide +kernel

def tags376_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [1, 4, 6, 0]), (3, [1, 0, 4, 7]), (13, [0, 5, 6, 1]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [2, 4, 6, 0]), (3, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (1, [4, 6, 0, 3]), (0, [0, 3, 4, 7]), (11, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (13, [5, 6, 4, 0]), (1, [0, 5, 4, 7]), (1, [4, 6, 0, 7]), (3, [5, 0, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (1, [5, 6, 1, 2]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (13, [3, 5, 6, 1]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (13, [4, 6, 5, 1]), (1, [1, 4, 5, 7]), (3, [4, 1, 6, 7]), (1, [5, 6, 1, 7]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (13, [3, 5, 6, 2]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (13, [4, 6, 5, 2]), (1, [2, 4, 5, 7]), (3, [4, 2, 6, 7]), (1, [5, 6, 2, 7]), (13, [5, 6, 4, 3]), (1, [3, 5, 4, 7]), (1, [4, 6, 3, 7]), (3, [5, 3, 6, 7]), (3, [6, 4, 5, 7])]
theorem tagsOK376_4 : checkFootprintTags B376 4 tags376_4 = true := by decide +kernel
theorem labelsOK376_4 : checkTagLabels models4 tags376_4 = true := by decide +kernel

def tags376_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 4, 6, 0, 3]), (222, [1, 2, 0, 3, 4, 7]), (3302, [0, 3, 5, 6, 1, 2]), (222, [0, 3, 1, 2, 5, 7]), (30, [0, 3, 1, 2, 6, 7]), (3308, [0, 4, 6, 5, 1, 2]), (94, [0, 4, 1, 2, 5, 7]), (94, [4, 0, 1, 2, 6, 7]), (77, [0, 5, 6, 1, 2, 7]), (3308, [1, 5, 6, 4, 0, 3]), (94, [1, 5, 0, 3, 4, 7]), (77, [1, 4, 6, 0, 3, 7]), (94, [5, 1, 0, 3, 6, 7]), (236, [0, 4, 6, 5, 1, 7]), (3308, [2, 5, 6, 4, 0, 3]), (94, [2, 5, 0, 3, 4, 7]), (77, [2, 4, 6, 0, 3, 7]), (94, [5, 2, 0, 3, 6, 7]), (236, [0, 4, 6, 5, 2, 7]), (77, [5, 6, 4, 0, 3, 7]), (3308, [3, 4, 6, 5, 1, 2]), (94, [3, 4, 1, 2, 5, 7]), (94, [4, 3, 1, 2, 6, 7]), (77, [3, 5, 6, 1, 2, 7]), (77, [4, 6, 5, 1, 2, 7]), (236, [1, 5, 6, 4, 3, 7]), (236, [2, 5, 6, 4, 3, 7])]
theorem tagsOK376_6 : checkFootprintTags B376 6 tags376_6 = true := by decide +kernel
theorem labelsOK376_6 : checkTagLabels models6 tags376_6 = true := by decide +kernel


theorem score376_0 : Erdos23Certificate89H8.block0 B376 = (-21796682915108344320000000000000) := by decide +kernel


theorem score376_1 : fastTagged1 B376 tags376_4 + 0 = (0) := by decide +kernel


theorem score376_2 : Erdos23Certificate89H8.independentPairScore B376 + (tg3 B376 tags376_6 + 0) = (0) := by decide +kernel


theorem score376_3 : fastTagged4 B376 tags376_4 + 0 = (-562621199965076774936337221760) := by decide +kernel


theorem score376_4 : taggedBlock4 B376 tags376_6 = (-5068946036407882460576488128000) := by decide +kernel


theorem score376_5 : Erdos23Certificate89H8.block5 B376 = (3701650587805336320000000000000) := by decide +kernel


theorem score376_6 : taggedBlock6 B376 tags376_6 = (8774475348979573100908508160000) := by decide +kernel


theorem score376_7 : taggedBlock7 B376 tags376_6 = (0) := by decide +kernel


theorem score376_8 : fastTagged15 B376 tags376_4 + 0 = (18391128568632546883974677502720) := by decide +kernel


theorem score376_9 : taggedBlock9 B376 tags376_6 = (23114621882068383744000000000000) := by decide +kernel


theorem score376_10 : fastTagged21 B376 tags376_4 + 0 = (-3092314548772095423116706938880) := by decide +kernel


theorem score376_11 : taggedBlock11 B376 tags376_6 = (0) := by decide +kernel


theorem score376_12 : taggedBlock12 B376 tags376_6 = (-19658501033876812800000000000000) := by decide +kernel


theorem score376_13 : fastTagged29 B376 tags376_3 + 0 = (6320326466753924199859810310400) := by decide +kernel


theorem score376_14 : fastTagged30 B376 tags376_4 + 0 = (7620661856100214983782132375040) := by decide +kernel


theorem score376_15 : fastTagged31 B376 tags376_4 + 0 = (-12762079133719542988666897320960) := by decide +kernel


theorem score376_16 : taggedBlock16 B376 tags376_6 = (-854952858695184480000000000000) := by decide +kernel


theorem score376_17 : fastTagged37 B376 tags376_3 + 0 = (18076769880603396799558926758400) := by decide +kernel


theorem score376_18 : taggedBlock18 B376 tags376_6 = (0) := by decide +kernel


theorem score376_19 : fastTagged43 B376 tags376_4 + 0 = (-8882454563722916105335824337920) := by decide +kernel


theorem score376_20 : taggedBlock20 B376 tags376_6 = (14145762418381440000000000000000) := by decide +kernel


theorem score376_21 : fastTagged48 B376 tags376_3 + 0 = (-1545119248416095973989653824000) := by decide +kernel


theorem score376_22 : fastTagged49 B376 tags376_2 + 0 = (-4024653014642578349647049280000) := by decide +kernel


theorem score376_23 : taggedBlock23 B376 tags376_6 = (0) := by decide +kernel


theorem score376_24 : fastTagged51 B376 tags376_2 + 0 = (2632078837295072198272043481600) := by decide +kernel


theorem score376_25 : Erdos23Certificate89H8.block25 B376 = (-22453977602927211264000000000000) := by decide +kernel


theorem score376_26 : taggedBlock26 B376 tags376_6 = (0) := by decide +kernel


theorem score376_27 : Erdos23Certificate89H8.compressedBlock27 B376 = (-2164614695930332800000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked376 : score (Erdos23Enumeration.matrix 8 0x1825b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B376 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B376 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B376 x y = Erdos23Certificate89H8Core.B376 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B376 symmetric Erdos23Certificate89H8Core.tags376_2  Erdos23Certificate89H8Core.tags376_3  Erdos23Certificate89H8Core.tags376_4  Erdos23Certificate89H8Core.tags376_6
    Erdos23Certificate89H8Core.tagsOK376_2 Erdos23Certificate89H8Core.labelsOK376_2 Erdos23Certificate89H8Core.tagsOK376_3 Erdos23Certificate89H8Core.labelsOK376_3 Erdos23Certificate89H8Core.tagsOK376_4 Erdos23Certificate89H8Core.labelsOK376_4 Erdos23Certificate89H8Core.tagsOK376_6 Erdos23Certificate89H8Core.labelsOK376_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score376_0, Erdos23Certificate89H8Core.score376_1, Erdos23Certificate89H8Core.score376_2, Erdos23Certificate89H8Core.score376_3, Erdos23Certificate89H8Core.score376_4, Erdos23Certificate89H8Core.score376_5, Erdos23Certificate89H8Core.score376_6, Erdos23Certificate89H8Core.score376_7, Erdos23Certificate89H8Core.score376_8, Erdos23Certificate89H8Core.score376_9, Erdos23Certificate89H8Core.score376_10, Erdos23Certificate89H8Core.score376_11, Erdos23Certificate89H8Core.score376_12, Erdos23Certificate89H8Core.score376_13, Erdos23Certificate89H8Core.score376_14, Erdos23Certificate89H8Core.score376_15, Erdos23Certificate89H8Core.score376_16, Erdos23Certificate89H8Core.score376_17, Erdos23Certificate89H8Core.score376_18, Erdos23Certificate89H8Core.score376_19, Erdos23Certificate89H8Core.score376_20, Erdos23Certificate89H8Core.score376_21, Erdos23Certificate89H8Core.score376_22, Erdos23Certificate89H8Core.score376_23, Erdos23Certificate89H8Core.score376_24, Erdos23Certificate89H8Core.score376_25, Erdos23Certificate89H8Core.score376_26, Erdos23Certificate89H8Core.score376_27]
  decide +kernel

end Erdos23Certificate89H8
