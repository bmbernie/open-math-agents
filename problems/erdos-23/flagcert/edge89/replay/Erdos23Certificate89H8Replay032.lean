import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B32 : Matrix 8 := fromRows 8 #[30, 1, 1, 1, 1, 0, 0, 0]

def tags32_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK32_2 : checkFootprintTags B32 2 tags32_2 = true := by decide +kernel
theorem labelsOK32_2 : checkTagLabels models2 tags32_2 = true := by decide +kernel

def tags32_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK32_3 : checkFootprintTags B32 3 tags32_3 = true := by decide +kernel
theorem labelsOK32_3 : checkTagLabels models3 tags32_3 = true := by decide +kernel

def tags32_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (3, [0, 1, 3, 5]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (3, [0, 1, 4, 5]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (3, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK32_4 : checkFootprintTags B32 4 tags32_4 = true := by decide +kernel
theorem labelsOK32_4 : checkTagLabels models4 tags32_4 = true := by decide +kernel

def tags32_6 : List (RootTag 8) := [(75, [0, 1, 2, 3, 4, 5]), (75, [0, 1, 2, 3, 4, 6]), (75, [0, 1, 2, 3, 4, 7]), (11, [0, 1, 2, 3, 5, 6]), (11, [0, 1, 2, 3, 5, 7]), (11, [0, 1, 2, 3, 6, 7]), (11, [0, 1, 2, 4, 5, 6]), (11, [0, 1, 2, 4, 5, 7]), (11, [0, 1, 2, 4, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (11, [0, 1, 3, 4, 5, 6]), (11, [0, 1, 3, 4, 5, 7]), (11, [0, 1, 3, 4, 6, 7]), (3, [0, 1, 3, 5, 6, 7]), (3, [0, 1, 4, 5, 6, 7]), (11, [0, 2, 3, 4, 5, 6]), (11, [0, 2, 3, 4, 5, 7]), (11, [0, 2, 3, 4, 6, 7]), (3, [0, 2, 3, 5, 6, 7]), (3, [0, 2, 4, 5, 6, 7]), (3, [0, 3, 4, 5, 6, 7]), (0, [1, 2, 3, 4, 5, 6]), (0, [1, 2, 3, 4, 5, 7]), (0, [1, 2, 3, 4, 6, 7]), (0, [1, 2, 3, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK32_6 : checkFootprintTags B32 6 tags32_6 = true := by decide +kernel
theorem labelsOK32_6 : checkTagLabels models6 tags32_6 = true := by decide +kernel


theorem score32_0 : Erdos23Certificate89H8.block0 B32 = (55435658122677127680000000000000) := by decide +kernel


theorem score32_1 : fastTagged1 B32 tags32_4 + 0 = (0) := by decide +kernel


theorem score32_2 : Erdos23Certificate89H8.independentPairScore B32 + (tg3 B32 tags32_6 + 0) = (-399938621254457725440000000000000) := by decide +kernel


theorem score32_3 : fastTagged4 B32 tags32_4 + 0 = (-49576268236991185840259846499840) := by decide +kernel


theorem score32_4 : taggedBlock4 B32 tags32_6 = (0) := by decide +kernel


theorem score32_5 : Erdos23Certificate89H8.block5 B32 = (-2225052123468894720000000000000) := by decide +kernel


theorem score32_6 : taggedBlock6 B32 tags32_6 = (-28196671923617218560000000000000) := by decide +kernel


theorem score32_7 : taggedBlock7 B32 tags32_6 = (0) := by decide +kernel


theorem score32_8 : fastTagged15 B32 tags32_4 + 0 = (0) := by decide +kernel


theorem score32_9 : taggedBlock9 B32 tags32_6 = (0) := by decide +kernel


theorem score32_10 : fastTagged21 B32 tags32_4 + 0 = (0) := by decide +kernel


theorem score32_11 : taggedBlock11 B32 tags32_6 = (11348892794996064000000000000000) := by decide +kernel


theorem score32_12 : taggedBlock12 B32 tags32_6 = (0) := by decide +kernel


theorem score32_13 : fastTagged29 B32 tags32_3 + 0 = (0) := by decide +kernel


theorem score32_14 : fastTagged30 B32 tags32_4 + 0 = (142670821093051247427443017420800) := by decide +kernel


theorem score32_15 : fastTagged31 B32 tags32_4 + 0 = (23070251693819548311533708083200) := by decide +kernel


theorem score32_16 : taggedBlock16 B32 tags32_6 = (0) := by decide +kernel


theorem score32_17 : fastTagged37 B32 tags32_3 + 0 = (102378847146937603889362211865600) := by decide +kernel


theorem score32_18 : taggedBlock18 B32 tags32_6 = (9308733416829665280000000000000) := by decide +kernel


theorem score32_19 : fastTagged43 B32 tags32_4 + 0 = (88284132900367903423910895275520) := by decide +kernel


theorem score32_20 : taggedBlock20 B32 tags32_6 = (0) := by decide +kernel


theorem score32_21 : fastTagged48 B32 tags32_3 + 0 = (25993605715784225749369064217600) := by decide +kernel


theorem score32_22 : fastTagged49 B32 tags32_2 + 0 = (439670404859194895281023744000) := by decide +kernel


theorem score32_23 : taggedBlock23 B32 tags32_6 = (0) := by decide +kernel


theorem score32_24 : fastTagged51 B32 tags32_2 + 0 = (410526748591613879467174732800) := by decide +kernel


theorem score32_25 : Erdos23Certificate89H8.block25 B32 = (14408720989478323200000000000000) := by decide +kernel


theorem score32_26 : taggedBlock26 B32 tags32_6 = (0) := by decide +kernel


theorem score32_27 : Erdos23Certificate89H8.compressedBlock27 B32 = (6036395957468775360000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked32 : score (Erdos23Enumeration.matrix 8 0x4b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B32 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B32 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B32 x y = Erdos23Certificate89H8Core.B32 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B32 symmetric Erdos23Certificate89H8Core.tags32_2  Erdos23Certificate89H8Core.tags32_3  Erdos23Certificate89H8Core.tags32_4  Erdos23Certificate89H8Core.tags32_6
    Erdos23Certificate89H8Core.tagsOK32_2 Erdos23Certificate89H8Core.labelsOK32_2 Erdos23Certificate89H8Core.tagsOK32_3 Erdos23Certificate89H8Core.labelsOK32_3 Erdos23Certificate89H8Core.tagsOK32_4 Erdos23Certificate89H8Core.labelsOK32_4 Erdos23Certificate89H8Core.tagsOK32_6 Erdos23Certificate89H8Core.labelsOK32_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score32_0, Erdos23Certificate89H8Core.score32_1, Erdos23Certificate89H8Core.score32_2, Erdos23Certificate89H8Core.score32_3, Erdos23Certificate89H8Core.score32_4, Erdos23Certificate89H8Core.score32_5, Erdos23Certificate89H8Core.score32_6, Erdos23Certificate89H8Core.score32_7, Erdos23Certificate89H8Core.score32_8, Erdos23Certificate89H8Core.score32_9, Erdos23Certificate89H8Core.score32_10, Erdos23Certificate89H8Core.score32_11, Erdos23Certificate89H8Core.score32_12, Erdos23Certificate89H8Core.score32_13, Erdos23Certificate89H8Core.score32_14, Erdos23Certificate89H8Core.score32_15, Erdos23Certificate89H8Core.score32_16, Erdos23Certificate89H8Core.score32_17, Erdos23Certificate89H8Core.score32_18, Erdos23Certificate89H8Core.score32_19, Erdos23Certificate89H8Core.score32_20, Erdos23Certificate89H8Core.score32_21, Erdos23Certificate89H8Core.score32_22, Erdos23Certificate89H8Core.score32_23, Erdos23Certificate89H8Core.score32_24, Erdos23Certificate89H8Core.score32_25, Erdos23Certificate89H8Core.score32_26, Erdos23Certificate89H8Core.score32_27]
  decide +kernel

end Erdos23Certificate89H8
