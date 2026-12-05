import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B2 : Matrix 8 := fromRows 8 #[2, 1, 8, 4, 0, 0, 0, 0]

def tags2_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK2_2 : checkFootprintTags B2 2 tags2_2 = true := by decide +kernel
theorem labelsOK2_2 : checkTagLabels models2 tags2_2 = true := by decide +kernel

def tags2_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (0, [0, 2, 4]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK2_3 : checkFootprintTags B2 3 tags2_3 = true := by decide +kernel
theorem labelsOK2_3 : checkTagLabels models3 tags2_3 = true := by decide +kernel

def tags2_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (1, [0, 1, 2, 4]), (1, [0, 1, 2, 5]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (1, [0, 1, 3, 4]), (1, [0, 1, 3, 5]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (1, [2, 3, 0, 4]), (1, [2, 3, 0, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (0, [0, 2, 4, 5]), (0, [0, 2, 4, 6]), (0, [0, 2, 4, 7]), (0, [0, 2, 5, 6]), (0, [0, 2, 5, 7]), (0, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK2_4 : checkFootprintTags B2 4 tags2_4 = true := by decide +kernel
theorem labelsOK2_4 : checkTagLabels models4 tags2_4 = true := by decide +kernel

def tags2_6 : List (RootTag 8) := [(12, [0, 2, 3, 1, 4, 5]), (12, [0, 2, 3, 1, 4, 6]), (12, [0, 2, 3, 1, 4, 7]), (12, [0, 2, 3, 1, 5, 6]), (12, [0, 2, 3, 1, 5, 7]), (12, [0, 2, 3, 1, 6, 7]), (1, [0, 1, 2, 4, 5, 6]), (1, [0, 1, 2, 4, 5, 7]), (1, [0, 1, 2, 4, 6, 7]), (1, [0, 1, 2, 5, 6, 7]), (1, [0, 1, 3, 4, 5, 6]), (1, [0, 1, 3, 4, 5, 7]), (1, [0, 1, 3, 4, 6, 7]), (1, [0, 1, 3, 5, 6, 7]), (1, [0, 1, 4, 5, 6, 7]), (1, [2, 3, 0, 4, 5, 6]), (1, [2, 3, 0, 4, 5, 7]), (1, [2, 3, 0, 4, 6, 7]), (1, [2, 3, 0, 5, 6, 7]), (0, [0, 2, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (1, [2, 3, 1, 4, 5, 6]), (1, [2, 3, 1, 4, 5, 7]), (1, [2, 3, 1, 4, 6, 7]), (1, [2, 3, 1, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK2_6 : checkFootprintTags B2 6 tags2_6 = true := by decide +kernel
theorem labelsOK2_6 : checkTagLabels models6 tags2_6 = true := by decide +kernel


theorem score2_0 : Erdos23Certificate89H8.block0 B2 = (81179771801938951680000000000000) := by decide +kernel


theorem score2_1 : fastTagged1 B2 tags2_4 + 0 = (14502964955331556340663951232000) := by decide +kernel


theorem score2_2 : Erdos23Certificate89H8.independentPairScore B2 + (tg3 B2 tags2_6 + 0) = (-61529018654531957760000000000000) := by decide +kernel


theorem score2_3 : fastTagged4 B2 tags2_4 + 0 = (15802738481288082164263634534400) := by decide +kernel


theorem score2_4 : taggedBlock4 B2 tags2_6 = (0) := by decide +kernel


theorem score2_5 : Erdos23Certificate89H8.block5 B2 = (0) := by decide +kernel


theorem score2_6 : taggedBlock6 B2 tags2_6 = (-98377574647108904830580059008000) := by decide +kernel


theorem score2_7 : taggedBlock7 B2 tags2_6 = (0) := by decide +kernel


theorem score2_8 : fastTagged15 B2 tags2_4 + 0 = (0) := by decide +kernel


theorem score2_9 : taggedBlock9 B2 tags2_6 = (0) := by decide +kernel


theorem score2_10 : fastTagged21 B2 tags2_4 + 0 = (0) := by decide +kernel


theorem score2_11 : taggedBlock11 B2 tags2_6 = (-172008831848721880320000000000000) := by decide +kernel


theorem score2_12 : taggedBlock12 B2 tags2_6 = (0) := by decide +kernel


theorem score2_13 : fastTagged29 B2 tags2_3 + 0 = (0) := by decide +kernel


theorem score2_14 : fastTagged30 B2 tags2_4 + 0 = (228669032562442675650164537487360) := by decide +kernel


theorem score2_15 : fastTagged31 B2 tags2_4 + 0 = (0) := by decide +kernel


theorem score2_16 : taggedBlock16 B2 tags2_6 = (0) := by decide +kernel


theorem score2_17 : fastTagged37 B2 tags2_3 + 0 = (42394832138576387690417443276800) := by decide +kernel


theorem score2_18 : taggedBlock18 B2 tags2_6 = (0) := by decide +kernel


theorem score2_19 : fastTagged43 B2 tags2_4 + 0 = (0) := by decide +kernel


theorem score2_20 : taggedBlock20 B2 tags2_6 = (0) := by decide +kernel


theorem score2_21 : fastTagged48 B2 tags2_3 + 0 = (-3678954384756712583485718092800) := by decide +kernel


theorem score2_22 : fastTagged49 B2 tags2_2 + 0 = (-710320742233898501716319232000) := by decide +kernel


theorem score2_23 : taggedBlock23 B2 tags2_6 = (0) := by decide +kernel


theorem score2_24 : fastTagged51 B2 tags2_2 + 0 = (0) := by decide +kernel


theorem score2_25 : Erdos23Certificate89H8.block25 B2 = (-148343429152424765952000000000000) := by decide +kernel


theorem score2_26 : taggedBlock26 B2 tags2_6 = (0) := by decide +kernel


theorem score2_27 : Erdos23Certificate89H8.compressedBlock27 B2 = (101992903573517510400000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked2 : score (Erdos23Enumeration.matrix 8 0x21) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B2 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B2 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B2 x y = Erdos23Certificate89H8Core.B2 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B2 symmetric Erdos23Certificate89H8Core.tags2_2  Erdos23Certificate89H8Core.tags2_3  Erdos23Certificate89H8Core.tags2_4  Erdos23Certificate89H8Core.tags2_6
    Erdos23Certificate89H8Core.tagsOK2_2 Erdos23Certificate89H8Core.labelsOK2_2 Erdos23Certificate89H8Core.tagsOK2_3 Erdos23Certificate89H8Core.labelsOK2_3 Erdos23Certificate89H8Core.tagsOK2_4 Erdos23Certificate89H8Core.labelsOK2_4 Erdos23Certificate89H8Core.tagsOK2_6 Erdos23Certificate89H8Core.labelsOK2_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score2_0, Erdos23Certificate89H8Core.score2_1, Erdos23Certificate89H8Core.score2_2, Erdos23Certificate89H8Core.score2_3, Erdos23Certificate89H8Core.score2_4, Erdos23Certificate89H8Core.score2_5, Erdos23Certificate89H8Core.score2_6, Erdos23Certificate89H8Core.score2_7, Erdos23Certificate89H8Core.score2_8, Erdos23Certificate89H8Core.score2_9, Erdos23Certificate89H8Core.score2_10, Erdos23Certificate89H8Core.score2_11, Erdos23Certificate89H8Core.score2_12, Erdos23Certificate89H8Core.score2_13, Erdos23Certificate89H8Core.score2_14, Erdos23Certificate89H8Core.score2_15, Erdos23Certificate89H8Core.score2_16, Erdos23Certificate89H8Core.score2_17, Erdos23Certificate89H8Core.score2_18, Erdos23Certificate89H8Core.score2_19, Erdos23Certificate89H8Core.score2_20, Erdos23Certificate89H8Core.score2_21, Erdos23Certificate89H8Core.score2_22, Erdos23Certificate89H8Core.score2_23, Erdos23Certificate89H8Core.score2_24, Erdos23Certificate89H8Core.score2_25, Erdos23Certificate89H8Core.score2_26, Erdos23Certificate89H8Core.score2_27]
  decide +kernel

end Erdos23Certificate89H8
