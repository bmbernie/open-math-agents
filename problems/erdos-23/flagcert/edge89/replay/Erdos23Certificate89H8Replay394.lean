import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B394 : Matrix 8 := fromRows 8 #[38, 217, 217, 38, 38, 25, 6, 6]

def tags394_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (1, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK394_2 : checkFootprintTags B394 2 tags394_2 = true := by decide +kernel
theorem labelsOK394_2 : checkTagLabels models2 tags394_2 = true := by decide +kernel

def tags394_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [5, 0, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (3, [7, 1, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (3, [1, 4, 7]), (1, [1, 6, 5]), (1, [1, 7, 5]), (3, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (3, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (3, [2, 4, 7]), (1, [2, 6, 5]), (1, [2, 7, 5]), (3, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK394_3 : checkFootprintTags B394 3 tags394_3 = true := by decide +kernel
theorem labelsOK394_3 : checkTagLabels models3 tags394_3 = true := by decide +kernel

def tags394_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (30, [0, 7, 1, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (11, [1, 0, 4, 7]), (13, [0, 1, 6, 5]), (13, [0, 1, 7, 5]), (11, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (11, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (13, [0, 2, 6, 5]), (13, [0, 2, 7, 5]), (11, [2, 0, 6, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 4, 6]), (3, [5, 0, 4, 7]), (0, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (30, [1, 2, 3, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (30, [1, 2, 4, 7]), (3, [6, 1, 2, 5]), (3, [7, 1, 2, 5]), (30, [1, 2, 6, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (13, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (13, [1, 4, 5, 6]), (13, [1, 4, 5, 7]), (11, [1, 4, 6, 7]), (3, [1, 6, 7, 5]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (11, [2, 3, 4, 7]), (13, [2, 3, 5, 6]), (13, [2, 3, 5, 7]), (11, [2, 3, 6, 7]), (13, [2, 4, 5, 6]), (13, [2, 4, 5, 7]), (11, [2, 4, 6, 7]), (3, [2, 6, 7, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK394_4 : checkFootprintTags B394 4 tags394_4 = true := by decide +kernel
theorem labelsOK394_4 : checkTagLabels models4 tags394_4 = true := by decide +kernel

def tags394_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (3294, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 6, 1, 2, 5]), (3576, [0, 3, 7, 1, 2, 5]), (3294, [1, 2, 0, 3, 6, 7]), (3576, [0, 4, 6, 1, 2, 5]), (3576, [0, 4, 7, 1, 2, 5]), (3294, [1, 2, 0, 4, 6, 7]), (3302, [1, 2, 0, 5, 6, 7]), (1246, [1, 5, 0, 3, 4, 6]), (1246, [1, 5, 0, 3, 4, 7]), (1099, [1, 0, 3, 4, 6, 7]), (1118, [1, 5, 0, 3, 6, 7]), (1118, [1, 5, 0, 4, 6, 7]), (1246, [2, 5, 0, 3, 4, 6]), (1246, [2, 5, 0, 3, 4, 7]), (1099, [2, 0, 3, 4, 6, 7]), (1118, [2, 5, 0, 3, 6, 7]), (1118, [2, 5, 0, 4, 6, 7]), (11, [5, 0, 3, 4, 6, 7]), (3576, [1, 2, 5, 3, 4, 6]), (3576, [1, 2, 5, 3, 4, 7]), (3294, [1, 2, 3, 4, 6, 7]), (3302, [1, 2, 3, 5, 6, 7]), (3302, [1, 2, 4, 5, 6, 7]), (1118, [1, 5, 3, 4, 6, 7]), (1118, [2, 5, 3, 4, 6, 7])]
theorem tagsOK394_6 : checkFootprintTags B394 6 tags394_6 = true := by decide +kernel
theorem labelsOK394_6 : checkTagLabels models6 tags394_6 = true := by decide +kernel


theorem score394_0 : Erdos23Certificate89H8.block0 B394 = (-60412853434001080320000000000000) := by decide +kernel


theorem score394_1 : fastTagged1 B394 tags394_4 + 0 = (0) := by decide +kernel


theorem score394_2 : Erdos23Certificate89H8.independentPairScore B394 + (tg3 B394 tags394_6 + 0) = (0) := by decide +kernel


theorem score394_3 : fastTagged4 B394 tags394_4 + 0 = (-277815422627271290562392592000) := by decide +kernel


theorem score394_4 : taggedBlock4 B394 tags394_6 = (26104680826435413151160238720000) := by decide +kernel


theorem score394_5 : Erdos23Certificate89H8.block5 B394 = (-4646266645287294720000000000000) := by decide +kernel


theorem score394_6 : taggedBlock6 B394 tags394_6 = (0) := by decide +kernel


theorem score394_7 : taggedBlock7 B394 tags394_6 = (0) := by decide +kernel


theorem score394_8 : fastTagged15 B394 tags394_4 + 0 = (46588064894149596577223745980160) := by decide +kernel


theorem score394_9 : taggedBlock9 B394 tags394_6 = (0) := by decide +kernel


theorem score394_10 : fastTagged21 B394 tags394_4 + 0 = (-30442569747464875917101025899520) := by decide +kernel


theorem score394_11 : taggedBlock11 B394 tags394_6 = (3361643590147476480000000000000) := by decide +kernel


theorem score394_12 : taggedBlock12 B394 tags394_6 = (-19935840151830556800000000000000) := by decide +kernel


theorem score394_13 : fastTagged29 B394 tags394_3 + 0 = (4214447331763102961723048160000) := by decide +kernel


theorem score394_14 : fastTagged30 B394 tags394_4 + 0 = (32796689593056313356700352663040) := by decide +kernel


theorem score394_15 : fastTagged31 B394 tags394_4 + 0 = (18532306937161208190435661209600) := by decide +kernel


theorem score394_16 : taggedBlock16 B394 tags394_6 = (0) := by decide +kernel


theorem score394_17 : fastTagged37 B394 tags394_3 + 0 = (-621342990714704347767266265600) := by decide +kernel


theorem score394_18 : taggedBlock18 B394 tags394_6 = (12070045882649587687516037376000) := by decide +kernel


theorem score394_19 : fastTagged43 B394 tags394_4 + 0 = (17041735995232941168671434705920) := by decide +kernel


theorem score394_20 : taggedBlock20 B394 tags394_6 = (-50057333598211188480000000000000) := by decide +kernel


theorem score394_21 : fastTagged48 B394 tags394_3 + 0 = (11721094564394362685716835395200) := by decide +kernel


theorem score394_22 : fastTagged49 B394 tags394_2 + 0 = (443120942880898077551995008000) := by decide +kernel


theorem score394_23 : taggedBlock23 B394 tags394_6 = (-6779752837749239040000000000000) := by decide +kernel


theorem score394_24 : fastTagged51 B394 tags394_2 + 0 = (-577389537863092228867847654400) := by decide +kernel


theorem score394_25 : Erdos23Certificate89H8.block25 B394 = (1848105707490282240000000000000) := by decide +kernel


theorem score394_26 : taggedBlock26 B394 tags394_6 = (1007694809953413120000000000000) := by decide +kernel


theorem score394_27 : Erdos23Certificate89H8.compressedBlock27 B394 = (-2087781488437962240000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked394 : score (Erdos23Enumeration.matrix 8 0xc365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B394 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B394 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B394 x y = Erdos23Certificate89H8Core.B394 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B394 symmetric Erdos23Certificate89H8Core.tags394_2  Erdos23Certificate89H8Core.tags394_3  Erdos23Certificate89H8Core.tags394_4  Erdos23Certificate89H8Core.tags394_6
    Erdos23Certificate89H8Core.tagsOK394_2 Erdos23Certificate89H8Core.labelsOK394_2 Erdos23Certificate89H8Core.tagsOK394_3 Erdos23Certificate89H8Core.labelsOK394_3 Erdos23Certificate89H8Core.tagsOK394_4 Erdos23Certificate89H8Core.labelsOK394_4 Erdos23Certificate89H8Core.tagsOK394_6 Erdos23Certificate89H8Core.labelsOK394_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score394_0, Erdos23Certificate89H8Core.score394_1, Erdos23Certificate89H8Core.score394_2, Erdos23Certificate89H8Core.score394_3, Erdos23Certificate89H8Core.score394_4, Erdos23Certificate89H8Core.score394_5, Erdos23Certificate89H8Core.score394_6, Erdos23Certificate89H8Core.score394_7, Erdos23Certificate89H8Core.score394_8, Erdos23Certificate89H8Core.score394_9, Erdos23Certificate89H8Core.score394_10, Erdos23Certificate89H8Core.score394_11, Erdos23Certificate89H8Core.score394_12, Erdos23Certificate89H8Core.score394_13, Erdos23Certificate89H8Core.score394_14, Erdos23Certificate89H8Core.score394_15, Erdos23Certificate89H8Core.score394_16, Erdos23Certificate89H8Core.score394_17, Erdos23Certificate89H8Core.score394_18, Erdos23Certificate89H8Core.score394_19, Erdos23Certificate89H8Core.score394_20, Erdos23Certificate89H8Core.score394_21, Erdos23Certificate89H8Core.score394_22, Erdos23Certificate89H8Core.score394_23, Erdos23Certificate89H8Core.score394_24, Erdos23Certificate89H8Core.score394_25, Erdos23Certificate89H8Core.score394_26, Erdos23Certificate89H8Core.score394_27]
  decide +kernel

end Erdos23Certificate89H8
