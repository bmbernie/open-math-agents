import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B15 : Matrix 8 := fromRows 8 #[50, 65, 8, 4, 1, 1, 2, 0]

def tags15_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK15_2 : checkFootprintTags B15 2 tags15_2 = true := by decide +kernel
theorem labelsOK15_2 : checkTagLabels models2 tags15_2 = true := by decide +kernel

def tags15_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (0, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK15_3 : checkFootprintTags B15 3 tags15_3 = true := by decide +kernel
theorem labelsOK15_3 : checkTagLabels models3 tags15_3 = true := by decide +kernel

def tags15_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (3, [1, 0, 6, 2]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (3, [1, 0, 6, 3]), (1, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (3, [0, 4, 5, 2]), (1, [0, 4, 2, 6]), (1, [0, 4, 2, 7]), (1, [0, 5, 2, 6]), (1, [0, 5, 2, 7]), (0, [0, 2, 6, 7]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (12, [1, 2, 3, 6]), (1, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (0, [1, 2, 4, 7]), (1, [1, 6, 2, 5]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (0, [1, 3, 4, 5]), (1, [1, 6, 3, 4]), (0, [1, 3, 4, 7]), (1, [1, 6, 3, 5]), (0, [1, 3, 5, 7]), (1, [1, 6, 3, 7]), (1, [1, 6, 4, 5]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK15_4 : checkFootprintTags B15 4 tags15_4 = true := by decide +kernel
theorem labelsOK15_4 : checkTagLabels models4 tags15_4 = true := by decide +kernel

def tags15_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1185, [0, 1, 2, 3, 6, 4]), (76, [0, 2, 3, 1, 4, 7]), (1185, [0, 1, 2, 3, 6, 5]), (76, [0, 2, 3, 1, 5, 7]), (76, [1, 2, 3, 0, 6, 7]), (77, [0, 1, 6, 4, 5, 2]), (11, [0, 1, 4, 5, 2, 7]), (13, [0, 1, 6, 4, 2, 7]), (13, [0, 1, 6, 5, 2, 7]), (77, [0, 1, 6, 4, 5, 3]), (11, [0, 1, 4, 5, 3, 7]), (13, [0, 1, 6, 4, 3, 7]), (13, [0, 1, 6, 5, 3, 7]), (77, [0, 1, 6, 4, 5, 7]), (76, [0, 2, 3, 4, 5, 6]), (76, [0, 2, 3, 4, 5, 7]), (12, [0, 2, 3, 4, 6, 7]), (12, [0, 2, 3, 5, 6, 7]), (3, [0, 4, 5, 2, 6, 7]), (3, [0, 4, 5, 3, 6, 7]), (12, [1, 2, 3, 6, 4, 5]), (1, [2, 3, 1, 4, 5, 7]), (12, [1, 2, 3, 6, 4, 7]), (12, [1, 2, 3, 6, 5, 7]), (1, [1, 6, 2, 4, 5, 7]), (1, [1, 6, 3, 4, 5, 7]), (1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK15_6 : checkFootprintTags B15 6 tags15_6 = true := by decide +kernel
theorem labelsOK15_6 : checkTagLabels models6 tags15_6 = true := by decide +kernel


theorem score15_0 : Erdos23Certificate89H8.block0 B15 = (42563601283046215680000000000000) := by decide +kernel


theorem score15_1 : fastTagged1 B15 tags15_4 + 0 = (13283544672944096921513562545280) := by decide +kernel


theorem score15_2 : Erdos23Certificate89H8.independentPairScore B15 + (tg3 B15 tags15_6 + 0) = (0) := by decide +kernel


theorem score15_3 : fastTagged4 B15 tags15_4 + 0 = (1353367479234392295843195734400) := by decide +kernel


theorem score15_4 : taggedBlock4 B15 tags15_6 = (0) := by decide +kernel


theorem score15_5 : Erdos23Certificate89H8.block5 B15 = (-104596467342554880000000000000) := by decide +kernel


theorem score15_6 : taggedBlock6 B15 tags15_6 = (-42833707787886921302823496224000) := by decide +kernel


theorem score15_7 : taggedBlock7 B15 tags15_6 = (0) := by decide +kernel


theorem score15_8 : fastTagged15 B15 tags15_4 + 0 = (0) := by decide +kernel


theorem score15_9 : taggedBlock9 B15 tags15_6 = (-7262352251043563520000000000000) := by decide +kernel


theorem score15_10 : fastTagged21 B15 tags15_4 + 0 = (7235622110849701764103998566400) := by decide +kernel


theorem score15_11 : taggedBlock11 B15 tags15_6 = (-58619070975963960000000000000000) := by decide +kernel


theorem score15_12 : taggedBlock12 B15 tags15_6 = (0) := by decide +kernel


theorem score15_13 : fastTagged29 B15 tags15_3 + 0 = (1917239736192572264744080656000) := by decide +kernel


theorem score15_14 : fastTagged30 B15 tags15_4 + 0 = (309883375912709392992888560640) := by decide +kernel


theorem score15_15 : fastTagged31 B15 tags15_4 + 0 = (2673274775914951585838712599040) := by decide +kernel


theorem score15_16 : taggedBlock16 B15 tags15_6 = (15163183334678060159023835520000) := by decide +kernel


theorem score15_17 : fastTagged37 B15 tags15_3 + 0 = (883440041173262131706212665600) := by decide +kernel


theorem score15_18 : taggedBlock18 B15 tags15_6 = (0) := by decide +kernel


theorem score15_19 : fastTagged43 B15 tags15_4 + 0 = (30089814919668032850453827439360) := by decide +kernel


theorem score15_20 : taggedBlock20 B15 tags15_6 = (1296244884844546560000000000000) := by decide +kernel


theorem score15_21 : fastTagged48 B15 tags15_3 + 0 = (-2540954745638830702013839776000) := by decide +kernel


theorem score15_22 : quadFast49 B15 tags15_2 + 0 = (-4015131622522031692254974400000) := by decide +kernel


theorem score15_23 : taggedBlock23 B15 tags15_6 = (0) := by decide +kernel


theorem score15_24 : fastTagged51 B15 tags15_2 + 0 = (1791306886441634384481751276800) := by decide +kernel


theorem score15_25 : Erdos23Certificate89H8.block25 B15 = (-16294947863629704192000000000000) := by decide +kernel


theorem score15_26 : taggedBlock26 B15 tags15_6 = (0) := by decide +kernel


theorem score15_27 : Erdos23Certificate89H8.compressedBlock27 B15 = (12976604393548783680000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked15 : score (Erdos23Enumeration.matrix 8 0x10461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B15 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B15 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B15 x y = Erdos23Certificate89H8Core.B15 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B15 symmetric Erdos23Certificate89H8Core.tags15_2  Erdos23Certificate89H8Core.tags15_3  Erdos23Certificate89H8Core.tags15_4  Erdos23Certificate89H8Core.tags15_6
    Erdos23Certificate89H8Core.tagsOK15_2 Erdos23Certificate89H8Core.labelsOK15_2 Erdos23Certificate89H8Core.tagsOK15_3 Erdos23Certificate89H8Core.labelsOK15_3 Erdos23Certificate89H8Core.tagsOK15_4 Erdos23Certificate89H8Core.labelsOK15_4 Erdos23Certificate89H8Core.tagsOK15_6 Erdos23Certificate89H8Core.labelsOK15_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score15_0, Erdos23Certificate89H8Core.score15_1, Erdos23Certificate89H8Core.score15_2, Erdos23Certificate89H8Core.score15_3, Erdos23Certificate89H8Core.score15_4, Erdos23Certificate89H8Core.score15_5, Erdos23Certificate89H8Core.score15_6, Erdos23Certificate89H8Core.score15_7, Erdos23Certificate89H8Core.score15_8, Erdos23Certificate89H8Core.score15_9, Erdos23Certificate89H8Core.score15_10, Erdos23Certificate89H8Core.score15_11, Erdos23Certificate89H8Core.score15_12, Erdos23Certificate89H8Core.score15_13, Erdos23Certificate89H8Core.score15_14, Erdos23Certificate89H8Core.score15_15, Erdos23Certificate89H8Core.score15_16, Erdos23Certificate89H8Core.score15_17, Erdos23Certificate89H8Core.score15_18, Erdos23Certificate89H8Core.score15_19, Erdos23Certificate89H8Core.score15_20, Erdos23Certificate89H8Core.score15_21, Erdos23Certificate89H8Core.score15_22, Erdos23Certificate89H8Core.score15_23, Erdos23Certificate89H8Core.score15_24, Erdos23Certificate89H8Core.score15_25, Erdos23Certificate89H8Core.score15_26, Erdos23Certificate89H8Core.score15_27]
  decide +kernel

end Erdos23Certificate89H8

