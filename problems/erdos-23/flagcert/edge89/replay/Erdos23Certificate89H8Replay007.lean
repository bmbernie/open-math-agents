import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B7 : Matrix 8 := fromRows 8 #[66, 129, 8, 4, 32, 16, 1, 2]

def tags7_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK7_2 : checkFootprintTags B7 2 tags7_2 = true := by decide +kernel
theorem labelsOK7_2 : checkTagLabels models2 tags7_2 = true := by decide +kernel

def tags7_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (1, [2, 3, 0]), (0, [0, 2, 4]), (0, [0, 2, 5]), (1, [0, 6, 2]), (0, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [4, 5, 0]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (1, [1, 7, 3]), (1, [4, 5, 1]), (0, [1, 4, 6]), (1, [1, 7, 4]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK7_3 : checkFootprintTags B7 3 tags7_3 = true := by decide +kernel
theorem labelsOK7_3 : checkTagLabels models3 tags7_3 = true := by decide +kernel

def tags7_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (1, [0, 1, 2, 4]), (1, [0, 1, 2, 5]), (3, [0, 1, 6, 2]), (3, [1, 0, 7, 2]), (1, [0, 1, 3, 4]), (1, [0, 1, 3, 5]), (3, [0, 1, 6, 3]), (3, [1, 0, 7, 3]), (12, [0, 4, 5, 1]), (3, [0, 1, 6, 4]), (3, [1, 0, 7, 4]), (3, [0, 1, 6, 5]), (3, [1, 0, 7, 5]), (13, [0, 1, 7, 6]), (1, [2, 3, 0, 4]), (1, [2, 3, 0, 5]), (12, [0, 2, 3, 6]), (1, [2, 3, 0, 7]), (1, [4, 5, 0, 2]), (1, [0, 6, 2, 4]), (0, [0, 2, 4, 7]), (1, [0, 6, 2, 5]), (0, [0, 2, 5, 7]), (1, [0, 6, 2, 7]), (1, [4, 5, 0, 3]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (1, [0, 6, 3, 5]), (0, [0, 3, 5, 7]), (1, [0, 6, 3, 7]), (12, [0, 4, 5, 6]), (1, [4, 5, 0, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (12, [1, 2, 3, 7]), (1, [4, 5, 1, 2]), (0, [1, 2, 4, 6]), (1, [1, 7, 2, 4]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (1, [1, 7, 2, 6]), (1, [4, 5, 1, 3]), (0, [1, 3, 4, 6]), (1, [1, 7, 3, 4]), (0, [1, 3, 5, 6]), (1, [1, 7, 3, 5]), (1, [1, 7, 3, 6]), (1, [4, 5, 1, 6]), (12, [1, 4, 5, 7]), (1, [1, 7, 4, 6]), (1, [1, 7, 5, 6]), (12, [2, 4, 5, 3]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (1, [4, 5, 2, 6]), (1, [4, 5, 2, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [4, 5, 3, 6]), (1, [4, 5, 3, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK7_4 : checkFootprintTags B7 4 tags7_4 = true := by decide +kernel
theorem labelsOK7_4 : checkTagLabels models4 tags7_4 = true := by decide +kernel

def tags7_6 : List (RootTag 8) := [(1184, [0, 2, 4, 5, 3, 1]), (76, [0, 2, 3, 1, 6, 4]), (76, [1, 2, 3, 0, 7, 4]), (76, [0, 2, 3, 1, 6, 5]), (76, [1, 2, 3, 0, 7, 5]), (1185, [0, 1, 2, 3, 7, 6]), (76, [0, 4, 5, 1, 6, 2]), (76, [1, 4, 5, 0, 7, 2]), (13, [0, 1, 7, 6, 2, 4]), (13, [0, 1, 7, 6, 2, 5]), (76, [0, 4, 5, 1, 6, 3]), (76, [1, 4, 5, 0, 7, 3]), (13, [0, 1, 7, 6, 3, 4]), (13, [0, 1, 7, 6, 3, 5]), (1185, [0, 1, 4, 5, 7, 6]), (1184, [0, 2, 4, 5, 3, 6]), (12, [2, 4, 5, 3, 0, 7]), (12, [0, 2, 3, 6, 4, 7]), (12, [0, 2, 3, 6, 5, 7]), (12, [0, 4, 5, 6, 2, 7]), (12, [0, 4, 5, 6, 3, 7]), (12, [2, 4, 5, 3, 1, 6]), (1184, [1, 2, 4, 5, 3, 7]), (12, [1, 2, 3, 7, 4, 6]), (12, [1, 2, 3, 7, 5, 6]), (12, [1, 4, 5, 7, 2, 6]), (12, [1, 4, 5, 7, 3, 6]), (12, [2, 4, 5, 3, 6, 7])]
theorem tagsOK7_6 : checkFootprintTags B7 6 tags7_6 = true := by decide +kernel
theorem labelsOK7_6 : checkTagLabels models6 tags7_6 = true := by decide +kernel


theorem score7_0 : Erdos23Certificate89H8.block0 B7 = (42563601283046215680000000000000) := by decide +kernel


theorem score7_1 : fastTagged1 B7 tags7_4 + 0 = (8144550205480068450179319302400) := by decide +kernel


theorem score7_2 : Erdos23Certificate89H8.independentPairScore B7 + (tg3 B7 tags7_6 + 0) = (41817324500139135316691976192000) := by decide +kernel


theorem score7_3 : fastTagged4 B7 tags7_4 + 0 = (-7159764943774080894534662630400) := by decide +kernel


theorem score7_4 : taggedBlock4 B7 tags7_6 = (0) := by decide +kernel


theorem score7_5 : Erdos23Certificate89H8.block5 B7 = (0) := by decide +kernel


theorem score7_6 : taggedBlock6 B7 tags7_6 = (-36056743546671798247155241152000) := by decide +kernel


theorem score7_7 : taggedBlock7 B7 tags7_6 = (0) := by decide +kernel


theorem score7_8 : fastTagged15 B7 tags7_4 + 0 = (0) := by decide +kernel


theorem score7_9 : taggedBlock9 B7 tags7_6 = (-5772410204453544960000000000000) := by decide +kernel


theorem score7_10 : fastTagged21 B7 tags7_4 + 0 = (8433628573839028153738997529600) := by decide +kernel


theorem score7_11 : taggedBlock11 B7 tags7_6 = (0) := by decide +kernel


theorem score7_12 : taggedBlock12 B7 tags7_6 = (0) := by decide +kernel


theorem score7_13 : fastTagged29 B7 tags7_3 + 0 = (340680348430690269953455257600) := by decide +kernel


theorem score7_14 : fastTagged30 B7 tags7_4 + 0 = (-25719136074469753051971930923520) := by decide +kernel


theorem score7_15 : fastTagged31 B7 tags7_4 + 0 = (0) := by decide +kernel


theorem score7_16 : taggedBlock16 B7 tags7_6 = (6075869091188117760000000000000) := by decide +kernel


theorem score7_17 : fastTagged37 B7 tags7_3 + 0 = (-64970361067514333416253452800) := by decide +kernel


theorem score7_18 : taggedBlock18 B7 tags7_6 = (0) := by decide +kernel


theorem score7_19 : fastTagged43 B7 tags7_4 + 0 = (11059164019012402982465909637120) := by decide +kernel


theorem score7_20 : taggedBlock20 B7 tags7_6 = (0) := by decide +kernel


theorem score7_21 : fastTagged48 B7 tags7_3 + 0 = (-10275509263580028115114695782400) := by decide +kernel


theorem score7_22 : fastTagged49 B7 tags7_2 + 0 = (-4981223745129460371101653248000) := by decide +kernel


theorem score7_23 : taggedBlock23 B7 tags7_6 = (0) := by decide +kernel


theorem score7_24 : fastTagged51 B7 tags7_2 + 0 = (-491374949077849939176128947200) := by decide +kernel


theorem score7_25 : Erdos23Certificate89H8.block25 B7 = (-45735632960677761024000000000000) := by decide +kernel


theorem score7_26 : taggedBlock26 B7 tags7_6 = (0) := by decide +kernel


theorem score7_27 : Erdos23Certificate89H8.compressedBlock27 B7 = (4074214360932334080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked7 : score (Erdos23Enumeration.matrix 8 0x40c021) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B7 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B7 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B7 x y = Erdos23Certificate89H8Core.B7 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B7 symmetric Erdos23Certificate89H8Core.tags7_2  Erdos23Certificate89H8Core.tags7_3  Erdos23Certificate89H8Core.tags7_4  Erdos23Certificate89H8Core.tags7_6
    Erdos23Certificate89H8Core.tagsOK7_2 Erdos23Certificate89H8Core.labelsOK7_2 Erdos23Certificate89H8Core.tagsOK7_3 Erdos23Certificate89H8Core.labelsOK7_3 Erdos23Certificate89H8Core.tagsOK7_4 Erdos23Certificate89H8Core.labelsOK7_4 Erdos23Certificate89H8Core.tagsOK7_6 Erdos23Certificate89H8Core.labelsOK7_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score7_0, Erdos23Certificate89H8Core.score7_1, Erdos23Certificate89H8Core.score7_2, Erdos23Certificate89H8Core.score7_3, Erdos23Certificate89H8Core.score7_4, Erdos23Certificate89H8Core.score7_5, Erdos23Certificate89H8Core.score7_6, Erdos23Certificate89H8Core.score7_7, Erdos23Certificate89H8Core.score7_8, Erdos23Certificate89H8Core.score7_9, Erdos23Certificate89H8Core.score7_10, Erdos23Certificate89H8Core.score7_11, Erdos23Certificate89H8Core.score7_12, Erdos23Certificate89H8Core.score7_13, Erdos23Certificate89H8Core.score7_14, Erdos23Certificate89H8Core.score7_15, Erdos23Certificate89H8Core.score7_16, Erdos23Certificate89H8Core.score7_17, Erdos23Certificate89H8Core.score7_18, Erdos23Certificate89H8Core.score7_19, Erdos23Certificate89H8Core.score7_20, Erdos23Certificate89H8Core.score7_21, Erdos23Certificate89H8Core.score7_22, Erdos23Certificate89H8Core.score7_23, Erdos23Certificate89H8Core.score7_24, Erdos23Certificate89H8Core.score7_25, Erdos23Certificate89H8Core.score7_26, Erdos23Certificate89H8Core.score7_27]
  decide +kernel

end Erdos23Certificate89H8
