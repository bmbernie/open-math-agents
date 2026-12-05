import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B31 : Matrix 8 := fromRows 8 #[14, 1, 1, 1, 0, 0, 0, 0]

def tags31_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK31_2 : checkFootprintTags B31 2 tags31_2 = true := by decide +kernel
theorem labelsOK31_2 : checkTagLabels models2 tags31_2 = true := by decide +kernel

def tags31_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK31_3 : checkFootprintTags B31 3 tags31_3 = true := by decide +kernel
theorem labelsOK31_3 : checkTagLabels models3 tags31_3 = true := by decide +kernel

def tags31_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (3, [0, 1, 2, 4]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [0, 1, 3, 4]), (3, [0, 1, 3, 5]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (1, [0, 2, 4, 5]), (1, [0, 2, 4, 6]), (1, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (1, [0, 3, 4, 5]), (1, [0, 3, 4, 6]), (1, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK31_4 : checkFootprintTags B31 4 tags31_4 = true := by decide +kernel
theorem labelsOK31_4 : checkTagLabels models4 tags31_4 = true := by decide +kernel

def tags31_6 : List (RootTag 8) := [(11, [0, 1, 2, 3, 4, 5]), (11, [0, 1, 2, 3, 4, 6]), (11, [0, 1, 2, 3, 4, 7]), (11, [0, 1, 2, 3, 5, 6]), (11, [0, 1, 2, 3, 5, 7]), (11, [0, 1, 2, 3, 6, 7]), (3, [0, 1, 2, 4, 5, 6]), (3, [0, 1, 2, 4, 5, 7]), (3, [0, 1, 2, 4, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (3, [0, 1, 3, 4, 5, 6]), (3, [0, 1, 3, 4, 5, 7]), (3, [0, 1, 3, 4, 6, 7]), (3, [0, 1, 3, 5, 6, 7]), (1, [0, 1, 4, 5, 6, 7]), (3, [0, 2, 3, 4, 5, 6]), (3, [0, 2, 3, 4, 5, 7]), (3, [0, 2, 3, 4, 6, 7]), (3, [0, 2, 3, 5, 6, 7]), (1, [0, 2, 4, 5, 6, 7]), (1, [0, 3, 4, 5, 6, 7]), (0, [1, 2, 3, 4, 5, 6]), (0, [1, 2, 3, 4, 5, 7]), (0, [1, 2, 3, 4, 6, 7]), (0, [1, 2, 3, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK31_6 : checkFootprintTags B31 6 tags31_6 = true := by decide +kernel
theorem labelsOK31_6 : checkTagLabels models6 tags31_6 = true := by decide +kernel


theorem score31_0 : Erdos23Certificate89H8.block0 B31 = (68307714962308039680000000000000) := by decide +kernel


theorem score31_1 : fastTagged1 B31 tags31_4 + 0 = (0) := by decide +kernel


theorem score31_2 : Erdos23Certificate89H8.independentPairScore B31 + (tg3 B31 tags31_6 + 0) = (-399938621254457725440000000000000) := by decide +kernel


theorem score31_3 : fastTagged4 B31 tags31_4 + 0 = (-91560755566174609747599593241600) := by decide +kernel


theorem score31_4 : taggedBlock4 B31 tags31_6 = (0) := by decide +kernel


theorem score31_5 : Erdos23Certificate89H8.block5 B31 = (-741684041156298240000000000000) := by decide +kernel


theorem score31_6 : taggedBlock6 B31 tags31_6 = (-84436818924743873280000000000000) := by decide +kernel


theorem score31_7 : taggedBlock7 B31 tags31_6 = (0) := by decide +kernel


theorem score31_8 : fastTagged15 B31 tags31_4 + 0 = (0) := by decide +kernel


theorem score31_9 : taggedBlock9 B31 tags31_6 = (0) := by decide +kernel


theorem score31_10 : fastTagged21 B31 tags31_4 + 0 = (0) := by decide +kernel


theorem score31_11 : taggedBlock11 B31 tags31_6 = (-47419002166909000320000000000000) := by decide +kernel


theorem score31_12 : taggedBlock12 B31 tags31_6 = (0) := by decide +kernel


theorem score31_13 : fastTagged29 B31 tags31_3 + 0 = (0) := by decide +kernel


theorem score31_14 : fastTagged30 B31 tags31_4 + 0 = (457637608523054425180340560112640) := by decide +kernel


theorem score31_15 : fastTagged31 B31 tags31_4 + 0 = (17877566334742373462924357683200) := by decide +kernel


theorem score31_16 : taggedBlock16 B31 tags31_6 = (0) := by decide +kernel


theorem score31_17 : fastTagged37 B31 tags31_3 + 0 = (54660871317112827497265515904000) := by decide +kernel


theorem score31_18 : taggedBlock18 B31 tags31_6 = (0) := by decide +kernel


theorem score31_19 : fastTagged43 B31 tags31_4 + 0 = (5564315040582008913840091238400) := by decide +kernel


theorem score31_20 : taggedBlock20 B31 tags31_6 = (0) := by decide +kernel


theorem score31_21 : fastTagged48 B31 tags31_3 + 0 = (11295290949032849925415557369600) := by decide +kernel


theorem score31_22 : fastTagged49 B31 tags31_2 + 0 = (-1982194727513479886297721600000) := by decide +kernel


theorem score31_23 : taggedBlock23 B31 tags31_6 = (0) := by decide +kernel


theorem score31_24 : fastTagged51 B31 tags31_2 + 0 = (2502419217449625313027133299200) := by decide +kernel


theorem score31_25 : Erdos23Certificate89H8.block25 B31 = (-42394345181346445056000000000000) := by decide +kernel


theorem score31_26 : taggedBlock26 B31 tags31_6 = (0) := by decide +kernel


theorem score31_27 : Erdos23Certificate89H8.compressedBlock27 B31 = (50467267227796151040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked31 : score (Erdos23Enumeration.matrix 8 0xb) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B31 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B31 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B31 x y = Erdos23Certificate89H8Core.B31 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B31 symmetric Erdos23Certificate89H8Core.tags31_2  Erdos23Certificate89H8Core.tags31_3  Erdos23Certificate89H8Core.tags31_4  Erdos23Certificate89H8Core.tags31_6
    Erdos23Certificate89H8Core.tagsOK31_2 Erdos23Certificate89H8Core.labelsOK31_2 Erdos23Certificate89H8Core.tagsOK31_3 Erdos23Certificate89H8Core.labelsOK31_3 Erdos23Certificate89H8Core.tagsOK31_4 Erdos23Certificate89H8Core.labelsOK31_4 Erdos23Certificate89H8Core.tagsOK31_6 Erdos23Certificate89H8Core.labelsOK31_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score31_0, Erdos23Certificate89H8Core.score31_1, Erdos23Certificate89H8Core.score31_2, Erdos23Certificate89H8Core.score31_3, Erdos23Certificate89H8Core.score31_4, Erdos23Certificate89H8Core.score31_5, Erdos23Certificate89H8Core.score31_6, Erdos23Certificate89H8Core.score31_7, Erdos23Certificate89H8Core.score31_8, Erdos23Certificate89H8Core.score31_9, Erdos23Certificate89H8Core.score31_10, Erdos23Certificate89H8Core.score31_11, Erdos23Certificate89H8Core.score31_12, Erdos23Certificate89H8Core.score31_13, Erdos23Certificate89H8Core.score31_14, Erdos23Certificate89H8Core.score31_15, Erdos23Certificate89H8Core.score31_16, Erdos23Certificate89H8Core.score31_17, Erdos23Certificate89H8Core.score31_18, Erdos23Certificate89H8Core.score31_19, Erdos23Certificate89H8Core.score31_20, Erdos23Certificate89H8Core.score31_21, Erdos23Certificate89H8Core.score31_22, Erdos23Certificate89H8Core.score31_23, Erdos23Certificate89H8Core.score31_24, Erdos23Certificate89H8Core.score31_25, Erdos23Certificate89H8Core.score31_26, Erdos23Certificate89H8Core.score31_27]
  decide +kernel

end Erdos23Certificate89H8
