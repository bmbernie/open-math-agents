import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B22 : Matrix 8 := fromRows 8 #[50, 1, 72, 132, 1, 1, 4, 8]

def tags22_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK22_2 : checkFootprintTags B22 2 tags22_2 = true := by decide +kernel
theorem labelsOK22_2 : checkTagLabels models2 tags22_2 = true := by decide +kernel

def tags22_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (1, [2, 6, 0]), (0, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [3, 7, 0]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [2, 6, 1]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (1, [3, 7, 1]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (0, [2, 4, 5]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK22_3 : checkFootprintTags B22 3 tags22_3 = true := by decide +kernel
theorem labelsOK22_3 : checkTagLabels models3 tags22_3 = true := by decide +kernel

def tags22_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (12, [0, 2, 6, 1]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (1, [0, 1, 3, 6]), (12, [0, 3, 7, 1]), (11, [0, 1, 4, 5]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (3, [2, 3, 6, 0]), (3, [3, 2, 7, 0]), (3, [0, 4, 5, 2]), (12, [0, 2, 6, 4]), (1, [0, 4, 2, 7]), (12, [0, 2, 6, 5]), (1, [0, 5, 2, 7]), (1, [2, 6, 0, 7]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (12, [0, 3, 7, 4]), (1, [0, 5, 3, 6]), (12, [0, 3, 7, 5]), (1, [3, 7, 0, 6]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (3, [2, 3, 6, 1]), (3, [3, 2, 7, 1]), (0, [1, 2, 4, 5]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (1, [2, 6, 1, 5]), (0, [1, 2, 5, 7]), (1, [2, 6, 1, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (1, [3, 7, 1, 4]), (0, [1, 3, 5, 6]), (1, [3, 7, 1, 5]), (1, [3, 7, 1, 6]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (3, [2, 3, 6, 4]), (3, [3, 2, 7, 4]), (3, [2, 3, 6, 5]), (3, [3, 2, 7, 5]), (13, [2, 3, 7, 6]), (1, [2, 6, 4, 5]), (0, [2, 4, 5, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (1, [3, 7, 4, 5]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK22_4 : checkFootprintTags B22 4 tags22_4 = true := by decide +kernel
theorem labelsOK22_4 : checkTagLabels models4 tags22_4 = true := by decide +kernel

def tags22_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1108, [0, 2, 3, 6, 1, 4]), (1108, [0, 3, 2, 7, 1, 4]), (1108, [0, 2, 3, 6, 1, 5]), (1108, [0, 3, 2, 7, 1, 5]), (1185, [2, 3, 0, 1, 7, 6]), (1100, [0, 2, 6, 1, 4, 5]), (11, [0, 1, 4, 5, 2, 7]), (76, [0, 2, 6, 1, 4, 7]), (76, [0, 2, 6, 1, 5, 7]), (11, [0, 1, 4, 5, 3, 6]), (1100, [0, 3, 7, 1, 4, 5]), (76, [0, 3, 7, 1, 4, 6]), (76, [0, 3, 7, 1, 5, 6]), (11, [0, 1, 4, 5, 6, 7]), (1108, [0, 2, 3, 6, 4, 5]), (1108, [0, 3, 2, 7, 4, 5]), (1185, [2, 3, 0, 4, 7, 6]), (1185, [2, 3, 0, 5, 7, 6]), (76, [0, 2, 6, 4, 5, 7]), (76, [0, 3, 7, 4, 5, 6]), (3, [2, 3, 6, 1, 4, 5]), (3, [3, 2, 7, 1, 4, 5]), (13, [2, 3, 7, 6, 1, 4]), (13, [2, 3, 7, 6, 1, 5]), (1, [2, 6, 1, 4, 5, 7]), (1, [3, 7, 1, 4, 5, 6]), (13, [2, 3, 7, 6, 4, 5])]
theorem tagsOK22_6 : checkFootprintTags B22 6 tags22_6 = true := by decide +kernel
theorem labelsOK22_6 : checkTagLabels models6 tags22_6 = true := by decide +kernel


theorem score22_0 : Erdos23Certificate89H8.block0 B22 = (29691544443415303680000000000000) := by decide +kernel


theorem score22_1 : fastTagged1 B22 tags22_4 + 0 = (-1211136893595860413407963978240) := by decide +kernel


theorem score22_2 : Erdos23Certificate89H8.independentPairScore B22 + (tg3 B22 tags22_6 + 0) = (0) := by decide +kernel


theorem score22_3 : fastTagged4 B22 tags22_4 + 0 = (-2455833001901746088401491317760) := by decide +kernel


theorem score22_4 : taggedBlock4 B22 tags22_6 = (0) := by decide +kernel


theorem score22_5 : Erdos23Certificate89H8.block5 B22 = (161649085893039360000000000000) := by decide +kernel


theorem score22_6 : taggedBlock6 B22 tags22_6 = (-12770219089440489600000000000000) := by decide +kernel


theorem score22_7 : taggedBlock7 B22 tags22_6 = (0) := by decide +kernel


theorem score22_8 : fastTagged15 B22 tags22_4 + 0 = (0) := by decide +kernel


theorem score22_9 : taggedBlock9 B22 tags22_6 = (9260837391379875840000000000000) := by decide +kernel


theorem score22_10 : fastTagged21 B22 tags22_4 + 0 = (1448554219472439756118012032000) := by decide +kernel


theorem score22_11 : taggedBlock11 B22 tags22_6 = (-26718152780292186606739137792000) := by decide +kernel


theorem score22_12 : taggedBlock12 B22 tags22_6 = (0) := by decide +kernel


theorem score22_13 : fastTagged29 B22 tags22_3 + 0 = (340680348430690269953455257600) := by decide +kernel


theorem score22_14 : fastTagged30 B22 tags22_4 + 0 = (-3139096505444520029340456349440) := by decide +kernel


theorem score22_15 : fastTagged31 B22 tags22_4 + 0 = (17425216144331048871077702238720) := by decide +kernel


theorem score22_16 : taggedBlock16 B22 tags22_6 = (-1681454054570959847160924480000) := by decide +kernel


theorem score22_17 : fastTagged37 B22 tags22_3 + 0 = (-8770900186743661746486496944000) := by decide +kernel


theorem score22_18 : taggedBlock18 B22 tags22_6 = (0) := by decide +kernel


theorem score22_19 : fastTagged43 B22 tags22_4 + 0 = (-8306390226595873241125574530560) := by decide +kernel


theorem score22_20 : taggedBlock20 B22 tags22_6 = (0) := by decide +kernel


theorem score22_21 : fastTagged48 B22 tags22_3 + 0 = (-11186374078989644817157132118400) := by decide +kernel


theorem score22_22 : fastTagged49 B22 tags22_2 + 0 = (-4714485965547590592948728448000) := by decide +kernel


theorem score22_23 : taggedBlock23 B22 tags22_6 = (0) := by decide +kernel


theorem score22_24 : fastTagged51 B22 tags22_2 + 0 = (2011044268371775373851004352000) := by decide +kernel


theorem score22_25 : Erdos23Certificate89H8.block25 B22 = (-13375728156278759040000000000000) := by decide +kernel


theorem score22_26 : taggedBlock26 B22 tags22_6 = (0) := by decide +kernel


theorem score22_27 : Erdos23Certificate89H8.compressedBlock27 B22 = (10163094423086183040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked22 : score (Erdos23Enumeration.matrix 8 0x1020461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B22 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B22 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B22 x y = Erdos23Certificate89H8Core.B22 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B22 symmetric Erdos23Certificate89H8Core.tags22_2  Erdos23Certificate89H8Core.tags22_3  Erdos23Certificate89H8Core.tags22_4  Erdos23Certificate89H8Core.tags22_6
    Erdos23Certificate89H8Core.tagsOK22_2 Erdos23Certificate89H8Core.labelsOK22_2 Erdos23Certificate89H8Core.tagsOK22_3 Erdos23Certificate89H8Core.labelsOK22_3 Erdos23Certificate89H8Core.tagsOK22_4 Erdos23Certificate89H8Core.labelsOK22_4 Erdos23Certificate89H8Core.tagsOK22_6 Erdos23Certificate89H8Core.labelsOK22_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score22_0, Erdos23Certificate89H8Core.score22_1, Erdos23Certificate89H8Core.score22_2, Erdos23Certificate89H8Core.score22_3, Erdos23Certificate89H8Core.score22_4, Erdos23Certificate89H8Core.score22_5, Erdos23Certificate89H8Core.score22_6, Erdos23Certificate89H8Core.score22_7, Erdos23Certificate89H8Core.score22_8, Erdos23Certificate89H8Core.score22_9, Erdos23Certificate89H8Core.score22_10, Erdos23Certificate89H8Core.score22_11, Erdos23Certificate89H8Core.score22_12, Erdos23Certificate89H8Core.score22_13, Erdos23Certificate89H8Core.score22_14, Erdos23Certificate89H8Core.score22_15, Erdos23Certificate89H8Core.score22_16, Erdos23Certificate89H8Core.score22_17, Erdos23Certificate89H8Core.score22_18, Erdos23Certificate89H8Core.score22_19, Erdos23Certificate89H8Core.score22_20, Erdos23Certificate89H8Core.score22_21, Erdos23Certificate89H8Core.score22_22, Erdos23Certificate89H8Core.score22_23, Erdos23Certificate89H8Core.score22_24, Erdos23Certificate89H8Core.score22_25, Erdos23Certificate89H8Core.score22_26, Erdos23Certificate89H8Core.score22_27]
  decide +kernel

end Erdos23Certificate89H8
