import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B33 : Matrix 8 := fromRows 8 #[62, 1, 1, 1, 1, 1, 0, 0]

def tags33_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK33_2 : checkFootprintTags B33 2 tags33_2 = true := by decide +kernel
theorem labelsOK33_2 : checkTagLabels models2 tags33_2 = true := by decide +kernel

def tags33_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (3, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK33_3 : checkFootprintTags B33 3 tags33_3 = true := by decide +kernel
theorem labelsOK33_3 : checkTagLabels models3 tags33_3 = true := by decide +kernel

def tags33_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (11, [0, 1, 3, 5]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (11, [0, 2, 3, 4]), (11, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (11, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (11, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (3, [0, 3, 5, 6]), (3, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK33_4 : checkFootprintTags B33 4 tags33_4 = true := by decide +kernel
theorem labelsOK33_4 : checkTagLabels models4 tags33_4 = true := by decide +kernel

def tags33_6 : List (RootTag 8) := [(1099, [0, 1, 2, 3, 4, 5]), (75, [0, 1, 2, 3, 4, 6]), (75, [0, 1, 2, 3, 4, 7]), (75, [0, 1, 2, 3, 5, 6]), (75, [0, 1, 2, 3, 5, 7]), (11, [0, 1, 2, 3, 6, 7]), (75, [0, 1, 2, 4, 5, 6]), (75, [0, 1, 2, 4, 5, 7]), (11, [0, 1, 2, 4, 6, 7]), (11, [0, 1, 2, 5, 6, 7]), (75, [0, 1, 3, 4, 5, 6]), (75, [0, 1, 3, 4, 5, 7]), (11, [0, 1, 3, 4, 6, 7]), (11, [0, 1, 3, 5, 6, 7]), (11, [0, 1, 4, 5, 6, 7]), (75, [0, 2, 3, 4, 5, 6]), (75, [0, 2, 3, 4, 5, 7]), (11, [0, 2, 3, 4, 6, 7]), (11, [0, 2, 3, 5, 6, 7]), (11, [0, 2, 4, 5, 6, 7]), (11, [0, 3, 4, 5, 6, 7]), (0, [1, 2, 3, 4, 5, 6]), (0, [1, 2, 3, 4, 5, 7]), (0, [1, 2, 3, 4, 6, 7]), (0, [1, 2, 3, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK33_6 : checkFootprintTags B33 6 tags33_6 = true := by decide +kernel
theorem labelsOK33_6 : checkTagLabels models6 tags33_6 = true := by decide +kernel


theorem score33_0 : Erdos23Certificate89H8.block0 B33 = (42563601283046215680000000000000) := by decide +kernel


theorem score33_1 : fastTagged1 B33 tags33_4 + 0 = (0) := by decide +kernel


theorem score33_2 : Erdos23Certificate89H8.independentPairScore B33 + (tg3 B33 tags33_6 + 0) = (-399938621254457725440000000000000) := by decide +kernel


theorem score33_3 : fastTagged4 B33 tags33_4 + 0 = (-20195332382256866965472494521600) := by decide +kernel


theorem score33_4 : taggedBlock4 B33 tags33_6 = (0) := by decide +kernel


theorem score33_5 : Erdos23Certificate89H8.block5 B33 = (-3708420205781491200000000000000) := by decide +kernel


theorem score33_6 : taggedBlock6 B33 tags33_6 = (0) := by decide +kernel


theorem score33_7 : taggedBlock7 B33 tags33_6 = (0) := by decide +kernel


theorem score33_8 : fastTagged15 B33 tags33_4 + 0 = (0) := by decide +kernel


theorem score33_9 : taggedBlock9 B33 tags33_6 = (0) := by decide +kernel


theorem score33_10 : fastTagged21 B33 tags33_4 + 0 = (0) := by decide +kernel


theorem score33_11 : taggedBlock11 B33 tags33_6 = (5916567849679872000000000000000) := by decide +kernel


theorem score33_12 : taggedBlock12 B33 tags33_6 = (0) := by decide +kernel


theorem score33_13 : fastTagged29 B33 tags33_3 + 0 = (0) := by decide +kernel


theorem score33_14 : fastTagged30 B33 tags33_4 + 0 = (109483290253043880919059460608000) := by decide +kernel


theorem score33_15 : fastTagged31 B33 tags33_4 + 0 = (69363618841201137616748018649600) := by decide +kernel


theorem score33_16 : taggedBlock16 B33 tags33_6 = (0) := by decide +kernel


theorem score33_17 : fastTagged37 B33 tags33_3 + 0 = (112262726980796531700818492928000) := by decide +kernel


theorem score33_18 : taggedBlock18 B33 tags33_6 = (22670491899018902400000000000000) := by decide +kernel


theorem score33_19 : fastTagged43 B33 tags33_4 + 0 = (-1007336894247106150700206080000) := by decide +kernel


theorem score33_20 : taggedBlock20 B33 tags33_6 = (0) := by decide +kernel


theorem score33_21 : fastTagged48 B33 tags33_3 + 0 = (30578615425558719331409874816000) := by decide +kernel


theorem score33_22 : fastTagged49 B33 tags33_2 + 0 = (21332124622682498173808286720000) := by decide +kernel


theorem score33_23 : taggedBlock23 B33 tags33_6 = (0) := by decide +kernel


theorem score33_24 : fastTagged51 B33 tags33_2 + 0 = (-6437966091323568816231600768000) := by decide +kernel


theorem score33_25 : Erdos23Certificate89H8.block25 B33 = (48692883833988387840000000000000) := by decide +kernel


theorem score33_26 : taggedBlock26 B33 tags33_6 = (5290397752255418880000000000000) := by decide +kernel


theorem score33_27 : Erdos23Certificate89H8.compressedBlock27 B33 = (-36999122046920953920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked33 : score (Erdos23Enumeration.matrix 8 0x44b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B33 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B33 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B33 x y = Erdos23Certificate89H8Core.B33 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B33 symmetric Erdos23Certificate89H8Core.tags33_2  Erdos23Certificate89H8Core.tags33_3  Erdos23Certificate89H8Core.tags33_4  Erdos23Certificate89H8Core.tags33_6
    Erdos23Certificate89H8Core.tagsOK33_2 Erdos23Certificate89H8Core.labelsOK33_2 Erdos23Certificate89H8Core.tagsOK33_3 Erdos23Certificate89H8Core.labelsOK33_3 Erdos23Certificate89H8Core.tagsOK33_4 Erdos23Certificate89H8Core.labelsOK33_4 Erdos23Certificate89H8Core.tagsOK33_6 Erdos23Certificate89H8Core.labelsOK33_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score33_0, Erdos23Certificate89H8Core.score33_1, Erdos23Certificate89H8Core.score33_2, Erdos23Certificate89H8Core.score33_3, Erdos23Certificate89H8Core.score33_4, Erdos23Certificate89H8Core.score33_5, Erdos23Certificate89H8Core.score33_6, Erdos23Certificate89H8Core.score33_7, Erdos23Certificate89H8Core.score33_8, Erdos23Certificate89H8Core.score33_9, Erdos23Certificate89H8Core.score33_10, Erdos23Certificate89H8Core.score33_11, Erdos23Certificate89H8Core.score33_12, Erdos23Certificate89H8Core.score33_13, Erdos23Certificate89H8Core.score33_14, Erdos23Certificate89H8Core.score33_15, Erdos23Certificate89H8Core.score33_16, Erdos23Certificate89H8Core.score33_17, Erdos23Certificate89H8Core.score33_18, Erdos23Certificate89H8Core.score33_19, Erdos23Certificate89H8Core.score33_20, Erdos23Certificate89H8Core.score33_21, Erdos23Certificate89H8Core.score33_22, Erdos23Certificate89H8Core.score33_23, Erdos23Certificate89H8Core.score33_24, Erdos23Certificate89H8Core.score33_25, Erdos23Certificate89H8Core.score33_26, Erdos23Certificate89H8Core.score33_27]
  decide +kernel

end Erdos23Certificate89H8
