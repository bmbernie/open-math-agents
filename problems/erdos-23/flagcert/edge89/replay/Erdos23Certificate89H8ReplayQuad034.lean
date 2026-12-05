import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B34 : Matrix 8 := fromRows 8 #[126, 1, 1, 1, 1, 1, 1, 0]

def tags34_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK34_2 : checkFootprintTags B34 2 tags34_2 = true := by decide +kernel
theorem labelsOK34_2 : checkTagLabels models2 tags34_2 = true := by decide +kernel

def tags34_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (3, [0, 3, 5]), (3, [0, 3, 6]), (1, [0, 3, 7]), (3, [0, 4, 5]), (3, [0, 4, 6]), (1, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK34_3 : checkFootprintTags B34 3 tags34_3 = true := by decide +kernel
theorem labelsOK34_3 : checkTagLabels models3 tags34_3 = true := by decide +kernel

def tags34_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (11, [0, 1, 3, 5]), (11, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (11, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (11, [0, 2, 3, 4]), (11, [0, 2, 3, 5]), (11, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (11, [0, 2, 4, 5]), (11, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (11, [0, 3, 4, 5]), (11, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (11, [0, 3, 5, 6]), (3, [0, 3, 5, 7]), (3, [0, 3, 6, 7]), (11, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (3, [0, 4, 6, 7]), (3, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK34_4 : checkFootprintTags B34 4 tags34_4 = true := by decide +kernel
theorem labelsOK34_4 : checkTagLabels models4 tags34_4 = true := by decide +kernel

def tags34_6 : List (RootTag 8) := [(1099, [0, 1, 2, 3, 4, 5]), (1099, [0, 1, 2, 3, 4, 6]), (75, [0, 1, 2, 3, 4, 7]), (1099, [0, 1, 2, 3, 5, 6]), (75, [0, 1, 2, 3, 5, 7]), (75, [0, 1, 2, 3, 6, 7]), (1099, [0, 1, 2, 4, 5, 6]), (75, [0, 1, 2, 4, 5, 7]), (75, [0, 1, 2, 4, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (1099, [0, 1, 3, 4, 5, 6]), (75, [0, 1, 3, 4, 5, 7]), (75, [0, 1, 3, 4, 6, 7]), (75, [0, 1, 3, 5, 6, 7]), (75, [0, 1, 4, 5, 6, 7]), (1099, [0, 2, 3, 4, 5, 6]), (75, [0, 2, 3, 4, 5, 7]), (75, [0, 2, 3, 4, 6, 7]), (75, [0, 2, 3, 5, 6, 7]), (75, [0, 2, 4, 5, 6, 7]), (75, [0, 3, 4, 5, 6, 7]), (0, [1, 2, 3, 4, 5, 6]), (0, [1, 2, 3, 4, 5, 7]), (0, [1, 2, 3, 4, 6, 7]), (0, [1, 2, 3, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK34_6 : checkFootprintTags B34 6 tags34_6 = true := by decide +kernel
theorem labelsOK34_6 : checkTagLabels models6 tags34_6 = true := by decide +kernel


theorem score34_0 : Erdos23Certificate89H8.block0 B34 = (29691544443415303680000000000000) := by decide +kernel


theorem score34_1 : fastTagged1 B34 tags34_4 + 0 = (0) := by decide +kernel


theorem score34_2 : Erdos23Certificate89H8.independentPairScore B34 + (tg3 B34 tags34_6 + 0) = (-399938621254457725440000000000000) := by decide +kernel


theorem score34_3 : fastTagged4 B34 tags34_4 + 0 = (-4401668298696506119729813766400) := by decide +kernel


theorem score34_4 : taggedBlock4 B34 tags34_6 = (0) := by decide +kernel


theorem score34_5 : Erdos23Certificate89H8.block5 B34 = (-3708420205781491200000000000000) := by decide +kernel


theorem score34_6 : taggedBlock6 B34 tags34_6 = (0) := by decide +kernel


theorem score34_7 : taggedBlock7 B34 tags34_6 = (0) := by decide +kernel


theorem score34_8 : fastTagged15 B34 tags34_4 + 0 = (0) := by decide +kernel


theorem score34_9 : taggedBlock9 B34 tags34_6 = (0) := by decide +kernel


theorem score34_10 : fastTagged21 B34 tags34_4 + 0 = (0) := by decide +kernel


theorem score34_11 : taggedBlock11 B34 tags34_6 = (0) := by decide +kernel


theorem score34_12 : taggedBlock12 B34 tags34_6 = (0) := by decide +kernel


theorem score34_13 : fastTagged29 B34 tags34_3 + 0 = (0) := by decide +kernel


theorem score34_14 : fastTagged30 B34 tags34_4 + 0 = (0) := by decide +kernel


theorem score34_15 : fastTagged31 B34 tags34_4 + 0 = (-80349496973350574050475412480000) := by decide +kernel


theorem score34_16 : taggedBlock16 B34 tags34_6 = (0) := by decide +kernel


theorem score34_17 : fastTagged37 B34 tags34_3 + 0 = (206228256966437973524228530944000) := by decide +kernel


theorem score34_18 : taggedBlock18 B34 tags34_6 = (21467808612908380800000000000000) := by decide +kernel


theorem score34_19 : fastTagged43 B34 tags34_4 + 0 = (169830154883363762524530955392000) := by decide +kernel


theorem score34_20 : taggedBlock20 B34 tags34_6 = (0) := by decide +kernel


theorem score34_21 : fastTagged48 B34 tags34_3 + 0 = (12670789874416931337075227232000) := by decide +kernel


theorem score34_22 : quadFast49 B34 tags34_2 + 0 = (44230096494968846696319919680000) := by decide +kernel


theorem score34_23 : taggedBlock23 B34 tags34_6 = (0) := by decide +kernel


theorem score34_24 : fastTagged51 B34 tags34_2 + 0 = (2096366638698303094710728064000) := by decide +kernel


theorem score34_25 : Erdos23Certificate89H8.block25 B34 = (54049373405675746560000000000000) := by decide +kernel


theorem score34_26 : taggedBlock26 B34 tags34_6 = (28152473753073479040000000000000) := by decide +kernel


theorem score34_27 : Erdos23Certificate89H8.compressedBlock27 B34 = (-80141056098051453120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked34 : score (Erdos23Enumeration.matrix 8 0x844b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B34 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B34 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B34 x y = Erdos23Certificate89H8Core.B34 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B34 symmetric Erdos23Certificate89H8Core.tags34_2  Erdos23Certificate89H8Core.tags34_3  Erdos23Certificate89H8Core.tags34_4  Erdos23Certificate89H8Core.tags34_6
    Erdos23Certificate89H8Core.tagsOK34_2 Erdos23Certificate89H8Core.labelsOK34_2 Erdos23Certificate89H8Core.tagsOK34_3 Erdos23Certificate89H8Core.labelsOK34_3 Erdos23Certificate89H8Core.tagsOK34_4 Erdos23Certificate89H8Core.labelsOK34_4 Erdos23Certificate89H8Core.tagsOK34_6 Erdos23Certificate89H8Core.labelsOK34_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score34_0, Erdos23Certificate89H8Core.score34_1, Erdos23Certificate89H8Core.score34_2, Erdos23Certificate89H8Core.score34_3, Erdos23Certificate89H8Core.score34_4, Erdos23Certificate89H8Core.score34_5, Erdos23Certificate89H8Core.score34_6, Erdos23Certificate89H8Core.score34_7, Erdos23Certificate89H8Core.score34_8, Erdos23Certificate89H8Core.score34_9, Erdos23Certificate89H8Core.score34_10, Erdos23Certificate89H8Core.score34_11, Erdos23Certificate89H8Core.score34_12, Erdos23Certificate89H8Core.score34_13, Erdos23Certificate89H8Core.score34_14, Erdos23Certificate89H8Core.score34_15, Erdos23Certificate89H8Core.score34_16, Erdos23Certificate89H8Core.score34_17, Erdos23Certificate89H8Core.score34_18, Erdos23Certificate89H8Core.score34_19, Erdos23Certificate89H8Core.score34_20, Erdos23Certificate89H8Core.score34_21, Erdos23Certificate89H8Core.score34_22, Erdos23Certificate89H8Core.score34_23, Erdos23Certificate89H8Core.score34_24, Erdos23Certificate89H8Core.score34_25, Erdos23Certificate89H8Core.score34_26, Erdos23Certificate89H8Core.score34_27]
  decide +kernel

end Erdos23Certificate89H8

