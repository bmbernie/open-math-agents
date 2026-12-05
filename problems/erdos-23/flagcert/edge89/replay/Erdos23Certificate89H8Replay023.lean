import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B23 : Matrix 8 := fromRows 8 #[18, 33, 8, 4, 1, 2, 0, 0]

def tags23_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK23_2 : checkFootprintTags B23 2 tags23_2 = true := by decide +kernel
theorem labelsOK23_2 : checkTagLabels models2 tags23_2 = true := by decide +kernel

def tags23_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK23_3 : checkFootprintTags B23 3 tags23_3 = true := by decide +kernel
theorem labelsOK23_3 : checkTagLabels models3 tags23_3 = true := by decide +kernel

def tags23_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [1, 0, 5, 2]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [1, 0, 5, 3]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (1, [2, 3, 0, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (1, [0, 4, 2, 5]), (1, [0, 4, 2, 6]), (1, [0, 4, 2, 7]), (0, [0, 2, 5, 6]), (0, [0, 2, 5, 7]), (0, [0, 2, 6, 7]), (1, [0, 4, 3, 5]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (12, [1, 2, 3, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (1, [1, 5, 2, 4]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (1, [1, 5, 2, 6]), (1, [1, 5, 2, 7]), (0, [1, 2, 6, 7]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (1, [1, 5, 3, 6]), (1, [1, 5, 3, 7]), (0, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK23_4 : checkFootprintTags B23 4 tags23_4 = true := by decide +kernel
theorem labelsOK23_4 : checkTagLabels models4 tags23_4 = true := by decide +kernel

def tags23_6 : List (RootTag 8) := [(1185, [0, 1, 2, 3, 5, 4]), (76, [0, 2, 3, 1, 4, 6]), (76, [0, 2, 3, 1, 4, 7]), (76, [1, 2, 3, 0, 5, 6]), (76, [1, 2, 3, 0, 5, 7]), (12, [0, 2, 3, 1, 6, 7]), (13, [0, 1, 5, 4, 2, 6]), (13, [0, 1, 5, 4, 2, 7]), (3, [0, 1, 4, 2, 6, 7]), (3, [1, 0, 5, 2, 6, 7]), (13, [0, 1, 5, 4, 3, 6]), (13, [0, 1, 5, 4, 3, 7]), (3, [0, 1, 4, 3, 6, 7]), (3, [1, 0, 5, 3, 6, 7]), (13, [0, 1, 5, 4, 6, 7]), (12, [0, 2, 3, 4, 5, 6]), (12, [0, 2, 3, 4, 5, 7]), (12, [0, 2, 3, 4, 6, 7]), (1, [2, 3, 0, 5, 6, 7]), (1, [0, 4, 2, 5, 6, 7]), (1, [0, 4, 3, 5, 6, 7]), (12, [1, 2, 3, 5, 4, 6]), (12, [1, 2, 3, 5, 4, 7]), (1, [2, 3, 1, 4, 6, 7]), (12, [1, 2, 3, 5, 6, 7]), (1, [1, 5, 2, 4, 6, 7]), (1, [1, 5, 3, 4, 6, 7]), (1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK23_6 : checkFootprintTags B23 6 tags23_6 = true := by decide +kernel
theorem labelsOK23_6 : checkTagLabels models6 tags23_6 = true := by decide +kernel


theorem score23_0 : Erdos23Certificate89H8.block0 B23 = (55435658122677127680000000000000) := by decide +kernel


theorem score23_1 : fastTagged1 B23 tags23_4 + 0 = (-6786127053116617745621489299200) := by decide +kernel


theorem score23_2 : Erdos23Certificate89H8.independentPairScore B23 + (tg3 B23 tags23_6 + 0) = (0) := by decide +kernel


theorem score23_3 : fastTagged4 B23 tags23_4 + 0 = (-5787229601925358342645633497600) := by decide +kernel


theorem score23_4 : taggedBlock4 B23 tags23_6 = (0) := by decide +kernel


theorem score23_5 : Erdos23Certificate89H8.block5 B23 = (0) := by decide +kernel


theorem score23_6 : taggedBlock6 B23 tags23_6 = (48309894959337409297677978816000) := by decide +kernel


theorem score23_7 : taggedBlock7 B23 tags23_6 = (0) := by decide +kernel


theorem score23_8 : fastTagged15 B23 tags23_4 + 0 = (0) := by decide +kernel


theorem score23_9 : taggedBlock9 B23 tags23_6 = (5374274492902170240000000000000) := by decide +kernel


theorem score23_10 : fastTagged21 B23 tags23_4 + 0 = (6634485216068607002557125273600) := by decide +kernel


theorem score23_11 : taggedBlock11 B23 tags23_6 = (12559852232562983040000000000000) := by decide +kernel


theorem score23_12 : taggedBlock12 B23 tags23_6 = (0) := by decide +kernel


theorem score23_13 : fastTagged29 B23 tags23_3 + 0 = (340680348430690269953455257600) := by decide +kernel


theorem score23_14 : fastTagged30 B23 tags23_4 + 0 = (-60134632358978608262550768994560) := by decide +kernel


theorem score23_15 : fastTagged31 B23 tags23_4 + 0 = (0) := by decide +kernel


theorem score23_16 : taggedBlock16 B23 tags23_6 = (-13159609080658508160000000000000) := by decide +kernel


theorem score23_17 : fastTagged37 B23 tags23_3 + 0 = (-7685452209440297191336676870400) := by decide +kernel


theorem score23_18 : taggedBlock18 B23 tags23_6 = (0) := by decide +kernel


theorem score23_19 : fastTagged43 B23 tags23_4 + 0 = (-9504529836713043525017238620160) := by decide +kernel


theorem score23_20 : taggedBlock20 B23 tags23_6 = (0) := by decide +kernel


theorem score23_21 : fastTagged48 B23 tags23_3 + 0 = (5115958664954522449744217260800) := by decide +kernel


theorem score23_22 : fastTagged49 B23 tags23_2 + 0 = (822001019263565394227369472000) := by decide +kernel


theorem score23_23 : taggedBlock23 B23 tags23_6 = (0) := by decide +kernel


theorem score23_24 : fastTagged51 B23 tags23_2 + 0 = (-491374949077849939176128947200) := by decide +kernel


theorem score23_25 : Erdos23Certificate89H8.block25 B23 = (-56586626223138595584000000000000) := by decide +kernel


theorem score23_26 : taggedBlock26 B23 tags23_6 = (0) := by decide +kernel


theorem score23_27 : Erdos23Certificate89H8.compressedBlock27 B23 = (25400858830204999680000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked23 : score (Erdos23Enumeration.matrix 8 0x861) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B23 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B23 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B23 x y = Erdos23Certificate89H8Core.B23 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B23 symmetric Erdos23Certificate89H8Core.tags23_2  Erdos23Certificate89H8Core.tags23_3  Erdos23Certificate89H8Core.tags23_4  Erdos23Certificate89H8Core.tags23_6
    Erdos23Certificate89H8Core.tagsOK23_2 Erdos23Certificate89H8Core.labelsOK23_2 Erdos23Certificate89H8Core.tagsOK23_3 Erdos23Certificate89H8Core.labelsOK23_3 Erdos23Certificate89H8Core.tagsOK23_4 Erdos23Certificate89H8Core.labelsOK23_4 Erdos23Certificate89H8Core.tagsOK23_6 Erdos23Certificate89H8Core.labelsOK23_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score23_0, Erdos23Certificate89H8Core.score23_1, Erdos23Certificate89H8Core.score23_2, Erdos23Certificate89H8Core.score23_3, Erdos23Certificate89H8Core.score23_4, Erdos23Certificate89H8Core.score23_5, Erdos23Certificate89H8Core.score23_6, Erdos23Certificate89H8Core.score23_7, Erdos23Certificate89H8Core.score23_8, Erdos23Certificate89H8Core.score23_9, Erdos23Certificate89H8Core.score23_10, Erdos23Certificate89H8Core.score23_11, Erdos23Certificate89H8Core.score23_12, Erdos23Certificate89H8Core.score23_13, Erdos23Certificate89H8Core.score23_14, Erdos23Certificate89H8Core.score23_15, Erdos23Certificate89H8Core.score23_16, Erdos23Certificate89H8Core.score23_17, Erdos23Certificate89H8Core.score23_18, Erdos23Certificate89H8Core.score23_19, Erdos23Certificate89H8Core.score23_20, Erdos23Certificate89H8Core.score23_21, Erdos23Certificate89H8Core.score23_22, Erdos23Certificate89H8Core.score23_23, Erdos23Certificate89H8Core.score23_24, Erdos23Certificate89H8Core.score23_25, Erdos23Certificate89H8Core.score23_26, Erdos23Certificate89H8Core.score23_27]
  decide +kernel

end Erdos23Certificate89H8
