import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B11 : Matrix 8 := fromRows 8 #[114, 1, 8, 4, 1, 1, 1, 0]

def tags11_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK11_2 : checkFootprintTags B11 2 tags11_2 = true := by decide +kernel
theorem labelsOK11_2 : checkTagLabels models2 tags11_2 = true := by decide +kernel

def tags11_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (1, [0, 6, 2]), (0, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (3, [0, 4, 5]), (3, [0, 4, 6]), (1, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK11_3 : checkFootprintTags B11 3 tags11_3 = true := by decide +kernel
theorem labelsOK11_3 : checkTagLabels models3 tags11_3 = true := by decide +kernel

def tags11_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (3, [0, 1, 6, 2]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (3, [0, 1, 6, 3]), (1, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (11, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (12, [0, 2, 3, 6]), (1, [2, 3, 0, 7]), (3, [0, 4, 5, 2]), (3, [0, 4, 6, 2]), (1, [0, 4, 2, 7]), (3, [0, 5, 6, 2]), (1, [0, 5, 2, 7]), (1, [0, 6, 2, 7]), (3, [0, 4, 5, 3]), (3, [0, 4, 6, 3]), (1, [0, 4, 3, 7]), (3, [0, 5, 6, 3]), (1, [0, 5, 3, 7]), (1, [0, 6, 3, 7]), (11, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (3, [0, 4, 6, 7]), (3, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK11_4 : checkFootprintTags B11 4 tags11_4 = true := by decide +kernel
theorem labelsOK11_4 : checkTagLabels models4 tags11_4 = true := by decide +kernel

def tags11_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1100, [0, 2, 3, 1, 4, 6]), (76, [0, 2, 3, 1, 4, 7]), (1100, [0, 2, 3, 1, 5, 6]), (76, [0, 2, 3, 1, 5, 7]), (76, [0, 2, 3, 1, 6, 7]), (75, [0, 1, 4, 5, 6, 2]), (11, [0, 1, 4, 5, 2, 7]), (11, [0, 1, 4, 6, 2, 7]), (11, [0, 1, 5, 6, 2, 7]), (75, [0, 1, 4, 5, 6, 3]), (11, [0, 1, 4, 5, 3, 7]), (11, [0, 1, 4, 6, 3, 7]), (11, [0, 1, 5, 6, 3, 7]), (75, [0, 1, 4, 5, 6, 7]), (1100, [0, 2, 3, 4, 5, 6]), (76, [0, 2, 3, 4, 5, 7]), (76, [0, 2, 3, 4, 6, 7]), (76, [0, 2, 3, 5, 6, 7]), (11, [0, 4, 5, 6, 2, 7]), (11, [0, 4, 5, 6, 3, 7]), (1, [2, 3, 1, 4, 5, 6]), (1, [2, 3, 1, 4, 5, 7]), (1, [2, 3, 1, 4, 6, 7]), (1, [2, 3, 1, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK11_6 : checkFootprintTags B11 6 tags11_6 = true := by decide +kernel
theorem labelsOK11_6 : checkTagLabels models6 tags11_6 = true := by decide +kernel


theorem score11_0 : Erdos23Certificate89H8.block0 B11 = (42563601283046215680000000000000) := by decide +kernel


theorem score11_1 : fastTagged1 B11 tags11_4 + 0 = (-10171570761737674031719149465600) := by decide +kernel


theorem score11_2 : Erdos23Certificate89H8.independentPairScore B11 + (tg3 B11 tags11_6 + 0) = (-72516343414269807360000000000000) := by decide +kernel


theorem score11_3 : fastTagged4 B11 tags11_4 + 0 = (-11182761691031204199676764034560) := by decide +kernel


theorem score11_4 : taggedBlock4 B11 tags11_6 = (0) := by decide +kernel


theorem score11_5 : Erdos23Certificate89H8.block5 B11 = (-418385869370219520000000000000) := by decide +kernel


theorem score11_6 : taggedBlock6 B11 tags11_6 = (0) := by decide +kernel


theorem score11_7 : taggedBlock7 B11 tags11_6 = (0) := by decide +kernel


theorem score11_8 : fastTagged15 B11 tags11_4 + 0 = (0) := by decide +kernel


theorem score11_9 : taggedBlock9 B11 tags11_6 = (0) := by decide +kernel


theorem score11_10 : fastTagged21 B11 tags11_4 + 0 = (0) := by decide +kernel


theorem score11_11 : taggedBlock11 B11 tags11_6 = (-23437708747859831040000000000000) := by decide +kernel


theorem score11_12 : taggedBlock12 B11 tags11_6 = (0) := by decide +kernel


theorem score11_13 : fastTagged29 B11 tags11_3 + 0 = (0) := by decide +kernel


theorem score11_14 : fastTagged30 B11 tags11_4 + 0 = (-11357842350682539375091007247360) := by decide +kernel


theorem score11_15 : fastTagged31 B11 tags11_4 + 0 = (17659555397786614150656820316160) := by decide +kernel


theorem score11_16 : taggedBlock16 B11 tags11_6 = (-25463338183783634169404920320000) := by decide +kernel


theorem score11_17 : fastTagged37 B11 tags11_3 + 0 = (7263104625513987898838119776000) := by decide +kernel


theorem score11_18 : taggedBlock18 B11 tags11_6 = (21989969204086477440000000000000) := by decide +kernel


theorem score11_19 : fastTagged43 B11 tags11_4 + 0 = (37058423061217269116951333061120) := by decide +kernel


theorem score11_20 : taggedBlock20 B11 tags11_6 = (0) := by decide +kernel


theorem score11_21 : fastTagged48 B11 tags11_3 + 0 = (166564932740863928529824966400) := by decide +kernel


theorem score11_22 : fastTagged49 B11 tags11_2 + 0 = (-632626816940216861230702080000) := by decide +kernel


theorem score11_23 : taggedBlock23 B11 tags11_6 = (0) := by decide +kernel


theorem score11_24 : fastTagged51 B11 tags11_2 + 0 = (410526748591613879467174732800) := by decide +kernel


theorem score11_25 : Erdos23Certificate89H8.block25 B11 = (13698286757083627776000000000000) := by decide +kernel


theorem score11_26 : taggedBlock26 B11 tags11_6 = (0) := by decide +kernel


theorem score11_27 : Erdos23Certificate89H8.compressedBlock27 B11 = (14223192369654945600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked11 : score (Erdos23Enumeration.matrix 8 0x8461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B11 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B11 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B11 x y = Erdos23Certificate89H8Core.B11 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B11 symmetric Erdos23Certificate89H8Core.tags11_2  Erdos23Certificate89H8Core.tags11_3  Erdos23Certificate89H8Core.tags11_4  Erdos23Certificate89H8Core.tags11_6
    Erdos23Certificate89H8Core.tagsOK11_2 Erdos23Certificate89H8Core.labelsOK11_2 Erdos23Certificate89H8Core.tagsOK11_3 Erdos23Certificate89H8Core.labelsOK11_3 Erdos23Certificate89H8Core.tagsOK11_4 Erdos23Certificate89H8Core.labelsOK11_4 Erdos23Certificate89H8Core.tagsOK11_6 Erdos23Certificate89H8Core.labelsOK11_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score11_0, Erdos23Certificate89H8Core.score11_1, Erdos23Certificate89H8Core.score11_2, Erdos23Certificate89H8Core.score11_3, Erdos23Certificate89H8Core.score11_4, Erdos23Certificate89H8Core.score11_5, Erdos23Certificate89H8Core.score11_6, Erdos23Certificate89H8Core.score11_7, Erdos23Certificate89H8Core.score11_8, Erdos23Certificate89H8Core.score11_9, Erdos23Certificate89H8Core.score11_10, Erdos23Certificate89H8Core.score11_11, Erdos23Certificate89H8Core.score11_12, Erdos23Certificate89H8Core.score11_13, Erdos23Certificate89H8Core.score11_14, Erdos23Certificate89H8Core.score11_15, Erdos23Certificate89H8Core.score11_16, Erdos23Certificate89H8Core.score11_17, Erdos23Certificate89H8Core.score11_18, Erdos23Certificate89H8Core.score11_19, Erdos23Certificate89H8Core.score11_20, Erdos23Certificate89H8Core.score11_21, Erdos23Certificate89H8Core.score11_22, Erdos23Certificate89H8Core.score11_23, Erdos23Certificate89H8Core.score11_24, Erdos23Certificate89H8Core.score11_25, Erdos23Certificate89H8Core.score11_26, Erdos23Certificate89H8Core.score11_27]
  decide +kernel

end Erdos23Certificate89H8
