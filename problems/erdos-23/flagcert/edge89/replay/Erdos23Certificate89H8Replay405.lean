import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B405 : Matrix 8 := fromRows 8 #[102, 153, 153, 102, 102, 25, 25, 6]

def tags405_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK405_2 : checkFootprintTags B405 2 tags405_2 = true := by decide +kernel
theorem labelsOK405_2 : checkTagLabels models2 tags405_2 = true := by decide +kernel

def tags405_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (3, [6, 0, 3]), (0, [0, 3, 7]), (3, [5, 0, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [7, 1, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (3, [1, 3, 7]), (3, [4, 1, 5]), (3, [4, 1, 6]), (3, [1, 4, 7]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [3, 2, 6]), (3, [2, 3, 7]), (3, [4, 2, 5]), (3, [4, 2, 6]), (3, [2, 4, 7]), (0, [2, 5, 6]), (1, [2, 7, 5]), (1, [2, 7, 6]), (3, [5, 3, 4]), (3, [6, 3, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (1, [3, 5, 7]), (1, [3, 6, 7]), (3, [4, 5, 6]), (1, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK405_3 : checkFootprintTags B405 3 tags405_3 = true := by decide +kernel
theorem labelsOK405_3 : checkTagLabels models3 tags405_3 = true := by decide +kernel

def tags405_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (30, [0, 7, 1, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (30, [0, 3, 1, 6]), (11, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (30, [0, 4, 1, 6]), (11, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 1, 7, 5]), (13, [0, 1, 7, 6]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (30, [0, 3, 2, 6]), (11, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (30, [0, 4, 2, 6]), (11, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (13, [0, 2, 7, 5]), (13, [0, 2, 7, 6]), (11, [5, 0, 3, 4]), (11, [6, 0, 3, 4]), (0, [0, 3, 4, 7]), (30, [0, 3, 5, 6]), (3, [5, 0, 3, 7]), (3, [6, 0, 3, 7]), (30, [0, 4, 5, 6]), (3, [5, 0, 4, 7]), (3, [6, 0, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (11, [3, 1, 2, 6]), (30, [1, 2, 3, 7]), (11, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (30, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (3, [7, 1, 2, 5]), (3, [7, 1, 2, 6]), (30, [1, 5, 3, 4]), (30, [1, 6, 3, 4]), (11, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (13, [1, 3, 5, 7]), (13, [1, 3, 6, 7]), (11, [4, 1, 5, 6]), (13, [1, 4, 5, 7]), (13, [1, 4, 6, 7]), (1, [1, 7, 5, 6]), (30, [2, 5, 3, 4]), (30, [2, 6, 3, 4]), (11, [2, 3, 4, 7]), (11, [3, 2, 5, 6]), (13, [2, 3, 5, 7]), (13, [2, 3, 6, 7]), (11, [4, 2, 5, 6]), (13, [2, 4, 5, 7]), (13, [2, 4, 6, 7]), (1, [2, 7, 5, 6]), (30, [3, 4, 5, 6]), (3, [5, 3, 4, 7]), (3, [6, 3, 4, 7]), (3, [3, 5, 6, 7]), (3, [4, 5, 6, 7])]
theorem tagsOK405_4 : checkFootprintTags B405 4 tags405_4 = true := by decide +kernel
theorem labelsOK405_4 : checkTagLabels models4 tags405_4 = true := by decide +kernel

def tags405_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (7672, [0, 3, 4, 1, 2, 6]), (3294, [1, 2, 0, 3, 4, 7]), (3294, [0, 3, 1, 2, 5, 6]), (3576, [0, 3, 7, 1, 2, 5]), (3576, [0, 3, 7, 1, 2, 6]), (3294, [0, 4, 1, 2, 5, 6]), (3576, [0, 4, 7, 1, 2, 5]), (3576, [0, 4, 7, 1, 2, 6]), (1118, [0, 7, 1, 2, 5, 6]), (7672, [0, 3, 4, 1, 5, 6]), (1246, [1, 5, 0, 3, 4, 7]), (1246, [1, 6, 0, 3, 4, 7]), (3302, [0, 3, 1, 7, 5, 6]), (3302, [0, 4, 1, 7, 5, 6]), (7672, [0, 3, 4, 2, 5, 6]), (1246, [2, 5, 0, 3, 4, 7]), (1246, [2, 6, 0, 3, 4, 7]), (3302, [0, 3, 2, 7, 5, 6]), (3302, [0, 4, 2, 7, 5, 6]), (222, [5, 6, 0, 3, 4, 7]), (3294, [3, 4, 1, 2, 5, 6]), (3576, [1, 2, 5, 3, 4, 7]), (3576, [1, 2, 6, 3, 4, 7]), (1118, [3, 7, 1, 2, 5, 6]), (1118, [4, 7, 1, 2, 5, 6]), (3302, [3, 4, 1, 7, 5, 6]), (3302, [3, 4, 2, 7, 5, 6])]
theorem tagsOK405_6 : checkFootprintTags B405 6 tags405_6 = true := by decide +kernel
theorem labelsOK405_6 : checkTagLabels models6 tags405_6 = true := by decide +kernel


theorem score405_0 : Erdos23Certificate89H8.block0 B405 = (-73284910273631992320000000000000) := by decide +kernel


theorem score405_1 : fastTagged1 B405 tags405_4 + 0 = (0) := by decide +kernel


theorem score405_2 : Erdos23Certificate89H8.independentPairScore B405 + (tg3 B405 tags405_6 + 0) = (0) := by decide +kernel


theorem score405_3 : fastTagged4 B405 tags405_4 + 0 = (465757349006178393602935210560) := by decide +kernel


theorem score405_4 : taggedBlock4 B405 tags405_6 = (33944716081983168688392802944000) := by decide +kernel


theorem score405_5 : Erdos23Certificate89H8.block5 B405 = (-8961839408976410880000000000000) := by decide +kernel


theorem score405_6 : taggedBlock6 B405 tags405_6 = (6500616853496450207505776640000) := by decide +kernel


theorem score405_7 : taggedBlock7 B405 tags405_6 = (0) := by decide +kernel


theorem score405_8 : fastTagged15 B405 tags405_4 + 0 = (50136341697781822043851593219840) := by decide +kernel


theorem score405_9 : taggedBlock9 B405 tags405_6 = (0) := by decide +kernel


theorem score405_10 : fastTagged21 B405 tags405_4 + 0 = (-14397785226372538841956450329600) := by decide +kernel


theorem score405_11 : taggedBlock11 B405 tags405_6 = (-2685699191765399040000000000000) := by decide +kernel


theorem score405_12 : taggedBlock12 B405 tags405_6 = (139674142893015561600000000000000) := by decide +kernel


theorem score405_13 : fastTagged29 B405 tags405_3 + 0 = (-965019877074369937516516128000) := by decide +kernel


theorem score405_14 : fastTagged30 B405 tags405_4 + 0 = (9807081219195507152891012966400) := by decide +kernel


theorem score405_15 : fastTagged31 B405 tags405_4 + 0 = (2457287880260189728638230023680) := by decide +kernel


theorem score405_16 : taggedBlock16 B405 tags405_6 = (0) := by decide +kernel


theorem score405_17 : fastTagged37 B405 tags405_3 + 0 = (-9396187920925601571142145856000) := by decide +kernel


theorem score405_18 : taggedBlock18 B405 tags405_6 = (-97520384590231884626518322688000) := by decide +kernel


theorem score405_19 : fastTagged43 B405 tags405_4 + 0 = (21619202752810102806184135806720) := by decide +kernel


theorem score405_20 : taggedBlock20 B405 tags405_6 = (-28431456362096578560000000000000) := by decide +kernel


theorem score405_21 : fastTagged48 B405 tags405_3 + 0 = (7256107814755606374447325353600) := by decide +kernel


theorem score405_22 : fastTagged49 B405 tags405_2 + 0 = (-946549636728258221721260352000) := by decide +kernel


theorem score405_23 : taggedBlock23 B405 tags405_6 = (-1312210226661143040000000000000) := by decide +kernel


theorem score405_24 : fastTagged51 B405 tags405_2 + 0 = (-10419362156656540609524592128000) := by decide +kernel


theorem score405_25 : Erdos23Certificate89H8.block25 B405 = (-23703367339999226880000000000000) := by decide +kernel


theorem score405_26 : taggedBlock26 B405 tags405_6 = (0) := by decide +kernel


theorem score405_27 : Erdos23Certificate89H8.compressedBlock27 B405 = (53208023370384960000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked405 : score (Erdos23Enumeration.matrix 8 0xcce5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B405 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B405 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B405 x y = Erdos23Certificate89H8Core.B405 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B405 symmetric Erdos23Certificate89H8Core.tags405_2  Erdos23Certificate89H8Core.tags405_3  Erdos23Certificate89H8Core.tags405_4  Erdos23Certificate89H8Core.tags405_6
    Erdos23Certificate89H8Core.tagsOK405_2 Erdos23Certificate89H8Core.labelsOK405_2 Erdos23Certificate89H8Core.tagsOK405_3 Erdos23Certificate89H8Core.labelsOK405_3 Erdos23Certificate89H8Core.tagsOK405_4 Erdos23Certificate89H8Core.labelsOK405_4 Erdos23Certificate89H8Core.tagsOK405_6 Erdos23Certificate89H8Core.labelsOK405_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score405_0, Erdos23Certificate89H8Core.score405_1, Erdos23Certificate89H8Core.score405_2, Erdos23Certificate89H8Core.score405_3, Erdos23Certificate89H8Core.score405_4, Erdos23Certificate89H8Core.score405_5, Erdos23Certificate89H8Core.score405_6, Erdos23Certificate89H8Core.score405_7, Erdos23Certificate89H8Core.score405_8, Erdos23Certificate89H8Core.score405_9, Erdos23Certificate89H8Core.score405_10, Erdos23Certificate89H8Core.score405_11, Erdos23Certificate89H8Core.score405_12, Erdos23Certificate89H8Core.score405_13, Erdos23Certificate89H8Core.score405_14, Erdos23Certificate89H8Core.score405_15, Erdos23Certificate89H8Core.score405_16, Erdos23Certificate89H8Core.score405_17, Erdos23Certificate89H8Core.score405_18, Erdos23Certificate89H8Core.score405_19, Erdos23Certificate89H8Core.score405_20, Erdos23Certificate89H8Core.score405_21, Erdos23Certificate89H8Core.score405_22, Erdos23Certificate89H8Core.score405_23, Erdos23Certificate89H8Core.score405_24, Erdos23Certificate89H8Core.score405_25, Erdos23Certificate89H8Core.score405_26, Erdos23Certificate89H8Core.score405_27]
  decide +kernel

end Erdos23Certificate89H8
