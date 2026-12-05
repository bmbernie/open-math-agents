import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B381 : Matrix 8 := fromRows 8 #[166, 25, 25, 38, 70, 73, 176, 65]

def tags381_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK381_2 : checkFootprintTags B381 2 tags381_2 = true := by decide +kernel
theorem labelsOK381_2 : checkTagLabels models2 tags381_2 = true := by decide +kernel

def tags381_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (1, [0, 7, 3]), (1, [0, 5, 4]), (1, [4, 6, 0]), (1, [0, 7, 4]), (3, [5, 0, 6]), (3, [0, 5, 7]), (3, [7, 0, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (1, [5, 6, 1]), (0, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (1, [6, 7, 2]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (3, [5, 3, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (3, [6, 4, 5]), (0, [4, 5, 7]), (3, [6, 4, 7]), (3, [6, 5, 7])]
theorem tagsOK381_3 : checkFootprintTags B381 3 tags381_3 = true := by decide +kernel
theorem labelsOK381_3 : checkTagLabels models3 tags381_3 = true := by decide +kernel

def tags381_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (13, [0, 1, 4, 5]), (13, [1, 4, 6, 0]), (13, [0, 1, 4, 7]), (13, [0, 5, 6, 1]), (11, [0, 1, 5, 7]), (13, [0, 7, 6, 1]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (13, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (13, [2, 4, 6, 0]), (13, [0, 2, 4, 7]), (13, [0, 5, 6, 2]), (11, [0, 2, 5, 7]), (13, [0, 7, 6, 2]), (3, [5, 0, 3, 4]), (1, [4, 6, 0, 3]), (1, [0, 7, 3, 4]), (11, [5, 0, 3, 6]), (13, [0, 5, 3, 7]), (3, [7, 0, 6, 3]), (13, [5, 6, 4, 0]), (3, [0, 5, 7, 4]), (13, [6, 7, 0, 4]), (30, [0, 6, 5, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (1, [5, 6, 1, 2]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (13, [3, 5, 6, 1]), (3, [3, 1, 5, 7]), (12, [1, 6, 7, 3]), (13, [4, 6, 5, 1]), (1, [1, 4, 5, 7]), (13, [4, 6, 7, 1]), (3, [6, 5, 7, 1]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (13, [3, 5, 6, 2]), (3, [3, 2, 5, 7]), (12, [2, 6, 7, 3]), (13, [4, 6, 5, 2]), (1, [2, 4, 5, 7]), (13, [4, 6, 7, 2]), (3, [6, 5, 7, 2]), (13, [5, 6, 4, 3]), (1, [3, 5, 4, 7]), (3, [6, 4, 7, 3]), (13, [5, 6, 7, 3]), (11, [6, 4, 5, 7])]
theorem tagsOK381_4 : checkFootprintTags B381 4 tags381_4 = true := by decide +kernel
theorem labelsOK381_4 : checkTagLabels models4 tags381_4 = true := by decide +kernel

def tags381_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 4, 6, 0, 3]), (3302, [1, 2, 0, 7, 3, 4]), (3302, [0, 3, 5, 6, 1, 2]), (1246, [0, 3, 1, 2, 5, 7]), (3298, [0, 3, 7, 6, 1, 2]), (3308, [0, 4, 6, 5, 1, 2]), (1118, [0, 4, 1, 2, 5, 7]), (3308, [0, 4, 6, 7, 1, 2]), (1118, [0, 6, 5, 7, 1, 2]), (3308, [1, 5, 6, 4, 0, 3]), (1197, [0, 1, 3, 5, 4, 7]), (1260, [1, 6, 7, 0, 4, 3]), (3448, [0, 3, 6, 5, 7, 1]), (3308, [0, 6, 4, 1, 5, 7]), (3308, [2, 5, 6, 4, 0, 3]), (1197, [0, 2, 3, 5, 4, 7]), (1260, [2, 6, 7, 0, 4, 3]), (3448, [0, 3, 6, 5, 7, 2]), (3308, [0, 6, 4, 2, 5, 7]), (1197, [5, 6, 7, 0, 4, 3]), (3308, [3, 4, 6, 5, 1, 2]), (94, [3, 4, 1, 2, 5, 7]), (3298, [4, 3, 6, 7, 1, 2]), (1110, [3, 6, 5, 7, 1, 2]), (1109, [4, 6, 5, 7, 1, 2]), (1260, [6, 1, 3, 5, 4, 7]), (1260, [6, 2, 3, 5, 4, 7])]
theorem tagsOK381_6 : checkFootprintTags B381 6 tags381_6 = true := by decide +kernel
theorem labelsOK381_6 : checkTagLabels models6 tags381_6 = true := by decide +kernel


theorem score381_0 : Erdos23Certificate89H8.block0 B381 = (-47540796594370168320000000000000) := by decide +kernel


theorem score381_1 : fastTagged1 B381 tags381_4 + 0 = (6530560812303484585619043567360) := by decide +kernel


theorem score381_2 : Erdos23Certificate89H8.independentPairScore B381 + (tg3 B381 tags381_6 + 0) = (0) := by decide +kernel


theorem score381_3 : fastTagged4 B381 tags381_4 + 0 = (163974688918594293513693057600) := by decide +kernel


theorem score381_4 : taggedBlock4 B381 tags381_6 = (12580246701955429580087573184000) := by decide +kernel


theorem score381_5 : Erdos23Certificate89H8.block5 B381 = (2129083984240456320000000000000) := by decide +kernel


theorem score381_6 : taggedBlock6 B381 tags381_6 = (44059658270095895042917711872000) := by decide +kernel


theorem score381_7 : taggedBlock7 B381 tags381_6 = (0) := by decide +kernel


theorem score381_8 : fastTagged15 B381 tags381_4 + 0 = (21007772126547904047026313584640) := by decide +kernel


theorem score381_9 : taggedBlock9 B381 tags381_6 = (-20126573160040226880000000000000) := by decide +kernel


theorem score381_10 : fastTagged21 B381 tags381_4 + 0 = (4021991548990449871090971467520) := by decide +kernel


theorem score381_11 : taggedBlock11 B381 tags381_6 = (-7863973408254676211149698432000) := by decide +kernel


theorem score381_12 : taggedBlock12 B381 tags381_6 = (-33306843271284918720000000000000) := by decide +kernel


theorem score381_13 : fastTagged29 B381 tags381_3 + 0 = (9578665497659020288195147632000) := by decide +kernel


theorem score381_14 : fastTagged30 B381 tags381_4 + 0 = (1975563250871249539260185483520) := by decide +kernel


theorem score381_15 : fastTagged31 B381 tags381_4 + 0 = (12137912443979337863916663893760) := by decide +kernel


theorem score381_16 : taggedBlock16 B381 tags381_6 = (0) := by decide +kernel


theorem score381_17 : fastTagged37 B381 tags381_3 + 0 = (16462332335724772069991092752000) := by decide +kernel


theorem score381_18 : taggedBlock18 B381 tags381_6 = (23973134659812011520000000000000) := by decide +kernel


theorem score381_19 : fastTagged43 B381 tags381_4 + 0 = (-630001932550246544454784316160) := by decide +kernel


theorem score381_20 : taggedBlock20 B381 tags381_6 = (-1767134424269712960000000000000) := by decide +kernel


theorem score381_21 : fastTagged48 B381 tags381_3 + 0 = (589350380016760554372435024000) := by decide +kernel


theorem score381_22 : fastTagged49 B381 tags381_2 + 0 = (164075192945711844475383936000) := by decide +kernel


theorem score381_23 : taggedBlock23 B381 tags381_6 = (-182251420369603200000000000000) := by decide +kernel


theorem score381_24 : fastTagged51 B381 tags381_2 + 0 = (2611504739339079148535440377600) := by decide +kernel


theorem score381_25 : Erdos23Certificate89H8.block25 B381 = (-18753129195286679424000000000000) := by decide +kernel


theorem score381_26 : taggedBlock26 B381 tags381_6 = (0) := by decide +kernel


theorem score381_27 : Erdos23Certificate89H8.compressedBlock27 B381 = (-27919763243800686720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked381 : score (Erdos23Enumeration.matrix 8 0x83825b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B381 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B381 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B381 x y = Erdos23Certificate89H8Core.B381 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B381 symmetric Erdos23Certificate89H8Core.tags381_2  Erdos23Certificate89H8Core.tags381_3  Erdos23Certificate89H8Core.tags381_4  Erdos23Certificate89H8Core.tags381_6
    Erdos23Certificate89H8Core.tagsOK381_2 Erdos23Certificate89H8Core.labelsOK381_2 Erdos23Certificate89H8Core.tagsOK381_3 Erdos23Certificate89H8Core.labelsOK381_3 Erdos23Certificate89H8Core.tagsOK381_4 Erdos23Certificate89H8Core.labelsOK381_4 Erdos23Certificate89H8Core.tagsOK381_6 Erdos23Certificate89H8Core.labelsOK381_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score381_0, Erdos23Certificate89H8Core.score381_1, Erdos23Certificate89H8Core.score381_2, Erdos23Certificate89H8Core.score381_3, Erdos23Certificate89H8Core.score381_4, Erdos23Certificate89H8Core.score381_5, Erdos23Certificate89H8Core.score381_6, Erdos23Certificate89H8Core.score381_7, Erdos23Certificate89H8Core.score381_8, Erdos23Certificate89H8Core.score381_9, Erdos23Certificate89H8Core.score381_10, Erdos23Certificate89H8Core.score381_11, Erdos23Certificate89H8Core.score381_12, Erdos23Certificate89H8Core.score381_13, Erdos23Certificate89H8Core.score381_14, Erdos23Certificate89H8Core.score381_15, Erdos23Certificate89H8Core.score381_16, Erdos23Certificate89H8Core.score381_17, Erdos23Certificate89H8Core.score381_18, Erdos23Certificate89H8Core.score381_19, Erdos23Certificate89H8Core.score381_20, Erdos23Certificate89H8Core.score381_21, Erdos23Certificate89H8Core.score381_22, Erdos23Certificate89H8Core.score381_23, Erdos23Certificate89H8Core.score381_24, Erdos23Certificate89H8Core.score381_25, Erdos23Certificate89H8Core.score381_26, Erdos23Certificate89H8Core.score381_27]
  decide +kernel

end Erdos23Certificate89H8
