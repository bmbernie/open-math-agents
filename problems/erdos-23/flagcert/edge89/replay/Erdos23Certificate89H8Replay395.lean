import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B395 : Matrix 8 := fromRows 8 #[166, 89, 89, 166, 38, 25, 6, 9]

def tags395_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK395_2 : checkFootprintTags B395 2 tags395_2 = true := by decide +kernel
theorem labelsOK395_2 : checkTagLabels models2 tags395_2 = true := by decide +kernel

def tags395_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (3, [7, 0, 3]), (3, [5, 0, 4]), (0, [0, 4, 6]), (1, [0, 7, 4]), (1, [0, 5, 6]), (3, [0, 5, 7]), (1, [0, 7, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 7, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (1, [3, 7, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK395_3 : checkFootprintTags B395 3 tags395_3 = true := by decide +kernel
theorem labelsOK395_3 : checkTagLabels models3 tags395_3 = true := by decide +kernel

def tags395_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (30, [0, 3, 1, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (13, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (11, [0, 1, 5, 7]), (13, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (30, [0, 3, 2, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 2, 6, 5]), (11, [0, 2, 5, 7]), (13, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (3, [7, 0, 3, 4]), (3, [5, 0, 3, 6]), (30, [0, 3, 5, 7]), (3, [7, 0, 3, 6]), (3, [5, 0, 4, 6]), (13, [0, 5, 4, 7]), (1, [0, 7, 4, 6]), (3, [0, 5, 7, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (11, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (13, [1, 3, 7, 4]), (13, [1, 3, 5, 6]), (11, [3, 1, 5, 7]), (13, [1, 3, 7, 6]), (13, [1, 4, 5, 6]), (3, [4, 1, 5, 7]), (3, [1, 4, 6, 7]), (1, [1, 6, 5, 7]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (13, [2, 3, 7, 4]), (13, [2, 3, 5, 6]), (11, [3, 2, 5, 7]), (13, [2, 3, 7, 6]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (13, [3, 5, 4, 7]), (1, [3, 7, 4, 6]), (3, [3, 5, 7, 6]), (1, [4, 5, 6, 7])]
theorem tagsOK395_4 : checkFootprintTags B395 4 tags395_4 = true := by decide +kernel
theorem labelsOK395_4 : checkTagLabels models4 tags395_4 = true := by decide +kernel

def tags395_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (3576, [0, 3, 4, 1, 2, 7]), (3576, [0, 3, 6, 1, 2, 5]), (3294, [0, 3, 1, 2, 5, 7]), (3576, [0, 3, 6, 1, 2, 7]), (3576, [0, 4, 6, 1, 2, 5]), (1246, [0, 4, 1, 2, 5, 7]), (3302, [1, 2, 0, 7, 4, 6]), (1118, [0, 6, 1, 2, 5, 7]), (1246, [1, 5, 0, 3, 4, 6]), (3576, [0, 3, 4, 1, 5, 7]), (1118, [1, 7, 0, 3, 4, 6]), (3302, [0, 3, 1, 6, 5, 7]), (1197, [0, 1, 4, 5, 6, 7]), (1246, [2, 5, 0, 3, 4, 6]), (3576, [0, 3, 4, 2, 5, 7]), (1118, [2, 7, 0, 3, 4, 6]), (3302, [0, 3, 2, 6, 5, 7]), (1197, [0, 2, 4, 5, 6, 7]), (94, [5, 7, 0, 3, 4, 6]), (3576, [1, 2, 5, 3, 4, 6]), (1246, [3, 4, 1, 2, 5, 7]), (3302, [1, 2, 3, 7, 4, 6]), (1118, [3, 6, 1, 2, 5, 7]), (94, [4, 6, 1, 2, 5, 7]), (1197, [1, 3, 5, 4, 7, 6]), (1197, [2, 3, 5, 4, 7, 6])]
theorem tagsOK395_6 : checkFootprintTags B395 6 tags395_6 = true := by decide +kernel
theorem labelsOK395_6 : checkTagLabels models6 tags395_6 = true := by decide +kernel


theorem score395_0 : Erdos23Certificate89H8.block0 B395 = (-60412853434001080320000000000000) := by decide +kernel


theorem score395_1 : fastTagged1 B395 tags395_4 + 0 = (0) := by decide +kernel


theorem score395_2 : Erdos23Certificate89H8.independentPairScore B395 + (tg3 B395 tags395_6 + 0) = (0) := by decide +kernel


theorem score395_3 : fastTagged4 B395 tags395_4 + 0 = (-1067520069623011584978888631680) := by decide +kernel


theorem score395_4 : taggedBlock4 B395 tags395_6 = (7467302303242432094137611456000) := by decide +kernel


theorem score395_5 : Erdos23Certificate89H8.block5 B395 = (-5198479644590749440000000000000) := by decide +kernel


theorem score395_6 : taggedBlock6 B395 tags395_6 = (0) := by decide +kernel


theorem score395_7 : taggedBlock7 B395 tags395_6 = (0) := by decide +kernel


theorem score395_8 : fastTagged15 B395 tags395_4 + 0 = (19362629938450650749923955973120) := by decide +kernel


theorem score395_9 : taggedBlock9 B395 tags395_6 = (94764868981231680000000000000000) := by decide +kernel


theorem score395_10 : fastTagged21 B395 tags395_4 + 0 = (-9616931331552423689280968171520) := by decide +kernel


theorem score395_11 : taggedBlock11 B395 tags395_6 = (-2685699191765399040000000000000) := by decide +kernel


theorem score395_12 : taggedBlock12 B395 tags395_6 = (7123242471244542720000000000000) := by decide +kernel


theorem score395_13 : fastTagged29 B395 tags395_3 + 0 = (-2676509268730317193509794304000) := by decide +kernel


theorem score395_14 : fastTagged30 B395 tags395_4 + 0 = (15198206290052453620734830146560) := by decide +kernel


theorem score395_15 : fastTagged31 B395 tags395_4 + 0 = (-11109474384767118494766038668800) := by decide +kernel


theorem score395_16 : taggedBlock16 B395 tags395_6 = (0) := by decide +kernel


theorem score395_17 : fastTagged37 B395 tags395_3 + 0 = (-13400214003938644102999614528000) := by decide +kernel


theorem score395_18 : taggedBlock18 B395 tags395_6 = (10091752883694440254327756032000) := by decide +kernel


theorem score395_19 : fastTagged43 B395 tags395_4 + 0 = (-9316859836067361501732930401280) := by decide +kernel


theorem score395_20 : taggedBlock20 B395 tags395_6 = (-13718454740349004800000000000000) := by decide +kernel


theorem score395_21 : fastTagged48 B395 tags395_3 + 0 = (6584828898321930599298303532800) := by decide +kernel


theorem score395_22 : fastTagged49 B395 tags395_2 + 0 = (-103133617132744626036529536000) := by decide +kernel


theorem score395_23 : taggedBlock23 B395 tags395_6 = (-1749613635548190720000000000000) := by decide +kernel


theorem score395_24 : fastTagged51 B395 tags395_2 + 0 = (-6869832143942895391418527296000) := by decide +kernel


theorem score395_25 : Erdos23Certificate89H8.block25 B395 = (-23121031497238870272000000000000) := by decide +kernel


theorem score395_26 : taggedBlock26 B395 tags395_6 = (0) := by decide +kernel


theorem score395_27 : Erdos23Certificate89H8.compressedBlock27 B395 = (207764662684360320000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked395 : score (Erdos23Enumeration.matrix 8 0x12365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B395 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B395 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B395 x y = Erdos23Certificate89H8Core.B395 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B395 symmetric Erdos23Certificate89H8Core.tags395_2  Erdos23Certificate89H8Core.tags395_3  Erdos23Certificate89H8Core.tags395_4  Erdos23Certificate89H8Core.tags395_6
    Erdos23Certificate89H8Core.tagsOK395_2 Erdos23Certificate89H8Core.labelsOK395_2 Erdos23Certificate89H8Core.tagsOK395_3 Erdos23Certificate89H8Core.labelsOK395_3 Erdos23Certificate89H8Core.tagsOK395_4 Erdos23Certificate89H8Core.labelsOK395_4 Erdos23Certificate89H8Core.tagsOK395_6 Erdos23Certificate89H8Core.labelsOK395_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score395_0, Erdos23Certificate89H8Core.score395_1, Erdos23Certificate89H8Core.score395_2, Erdos23Certificate89H8Core.score395_3, Erdos23Certificate89H8Core.score395_4, Erdos23Certificate89H8Core.score395_5, Erdos23Certificate89H8Core.score395_6, Erdos23Certificate89H8Core.score395_7, Erdos23Certificate89H8Core.score395_8, Erdos23Certificate89H8Core.score395_9, Erdos23Certificate89H8Core.score395_10, Erdos23Certificate89H8Core.score395_11, Erdos23Certificate89H8Core.score395_12, Erdos23Certificate89H8Core.score395_13, Erdos23Certificate89H8Core.score395_14, Erdos23Certificate89H8Core.score395_15, Erdos23Certificate89H8Core.score395_16, Erdos23Certificate89H8Core.score395_17, Erdos23Certificate89H8Core.score395_18, Erdos23Certificate89H8Core.score395_19, Erdos23Certificate89H8Core.score395_20, Erdos23Certificate89H8Core.score395_21, Erdos23Certificate89H8Core.score395_22, Erdos23Certificate89H8Core.score395_23, Erdos23Certificate89H8Core.score395_24, Erdos23Certificate89H8Core.score395_25, Erdos23Certificate89H8Core.score395_26, Erdos23Certificate89H8Core.score395_27]
  decide +kernel

end Erdos23Certificate89H8
