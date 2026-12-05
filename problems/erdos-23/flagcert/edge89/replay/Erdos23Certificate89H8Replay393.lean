import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B393 : Matrix 8 := fromRows 8 #[38, 217, 89, 38, 38, 25, 6, 2]

def tags393_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK393_2 : checkFootprintTags B393 2 tags393_2 = true := by decide +kernel
theorem labelsOK393_2 : checkTagLabels models2 tags393_2 = true := by decide +kernel

def tags393_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [5, 0, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (3, [1, 4, 7]), (1, [1, 6, 5]), (1, [1, 7, 5]), (3, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK393_3 : checkFootprintTags B393 3 tags393_3 = true := by decide +kernel
theorem labelsOK393_3 : checkTagLabels models3 tags393_3 = true := by decide +kernel

def tags393_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (11, [1, 0, 4, 7]), (13, [0, 1, 6, 5]), (13, [0, 1, 7, 5]), (11, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 6, 5]), (3, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 4, 6]), (3, [5, 0, 4, 7]), (0, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (13, [1, 3, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (13, [1, 4, 2, 7]), (3, [6, 1, 2, 5]), (1, [1, 7, 2, 5]), (13, [1, 6, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (13, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (13, [1, 4, 5, 6]), (13, [1, 4, 5, 7]), (11, [1, 4, 6, 7]), (3, [1, 6, 7, 5]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (13, [2, 3, 5, 6]), (3, [3, 2, 5, 7]), (3, [2, 3, 6, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK393_4 : checkFootprintTags B393 4 tags393_4 = true := by decide +kernel
theorem labelsOK393_4 : checkTagLabels models4 tags393_4 = true := by decide +kernel

def tags393_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (1246, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 6, 1, 2, 5]), (3302, [0, 3, 1, 7, 2, 5]), (1246, [1, 2, 0, 3, 6, 7]), (3576, [0, 4, 6, 1, 2, 5]), (3302, [0, 4, 1, 7, 2, 5]), (1246, [1, 2, 0, 4, 6, 7]), (1197, [0, 1, 6, 2, 7, 5]), (1246, [1, 5, 0, 3, 4, 6]), (1246, [1, 5, 0, 3, 4, 7]), (1099, [1, 0, 3, 4, 6, 7]), (1118, [1, 5, 0, 3, 6, 7]), (1118, [1, 5, 0, 4, 6, 7]), (1246, [2, 5, 0, 3, 4, 6]), (222, [2, 5, 0, 3, 4, 7]), (75, [2, 0, 3, 4, 6, 7]), (94, [2, 5, 0, 3, 6, 7]), (94, [2, 5, 0, 4, 6, 7]), (11, [5, 0, 3, 4, 6, 7]), (3576, [1, 2, 5, 3, 4, 6]), (3302, [3, 4, 1, 7, 2, 5]), (1246, [1, 2, 3, 4, 6, 7]), (1197, [1, 3, 2, 6, 5, 7]), (1197, [1, 4, 2, 6, 5, 7]), (1118, [1, 5, 3, 4, 6, 7]), (94, [2, 5, 3, 4, 6, 7])]
theorem tagsOK393_6 : checkFootprintTags B393 6 tags393_6 = true := by decide +kernel
theorem labelsOK393_6 : checkTagLabels models6 tags393_6 = true := by decide +kernel


theorem score393_0 : Erdos23Certificate89H8.block0 B393 = (-47540796594370168320000000000000) := by decide +kernel


theorem score393_1 : fastTagged1 B393 tags393_4 + 0 = (0) := by decide +kernel


theorem score393_2 : Erdos23Certificate89H8.independentPairScore B393 + (tg3 B393 tags393_6 + 0) = (0) := by decide +kernel


theorem score393_3 : fastTagged4 B393 tags393_4 + 0 = (184671433437961816940860062720) := by decide +kernel


theorem score393_4 : taggedBlock4 B393 tags393_6 = (-19879236713852241055398750528000) := by decide +kernel


theorem score393_5 : Erdos23Certificate89H8.block5 B393 = (-3188079194001609600000000000000) := by decide +kernel


theorem score393_6 : taggedBlock6 B393 tags393_6 = (6758606902014655271408141856000) := by decide +kernel


theorem score393_7 : taggedBlock7 B393 tags393_6 = (0) := by decide +kernel


theorem score393_8 : fastTagged15 B393 tags393_4 + 0 = (21379859414996373883751718746880) := by decide +kernel


theorem score393_9 : taggedBlock9 B393 tags393_6 = (-13719217789774062720000000000000) := by decide +kernel


theorem score393_10 : fastTagged21 B393 tags393_4 + 0 = (-15389475523980777271426621040640) := by decide +kernel


theorem score393_11 : taggedBlock11 B393 tags393_6 = (1565953508547711360000000000000) := by decide +kernel


theorem score393_12 : taggedBlock12 B393 tags393_6 = (-19668185891964086400000000000000) := by decide +kernel


theorem score393_13 : fastTagged29 B393 tags393_3 + 0 = (5231998881969037007468475513600) := by decide +kernel


theorem score393_14 : fastTagged30 B393 tags393_4 + 0 = (1342767614411181653847864391680) := by decide +kernel


theorem score393_15 : fastTagged31 B393 tags393_4 + 0 = (31890132223026979393144006421760) := by decide +kernel


theorem score393_16 : taggedBlock16 B393 tags393_6 = (0) := by decide +kernel


theorem score393_17 : fastTagged37 B393 tags393_3 + 0 = (10691309145243414324670422681600) := by decide +kernel


theorem score393_18 : taggedBlock18 B393 tags393_6 = (13276462678551653303850462720000) := by decide +kernel


theorem score393_19 : fastTagged43 B393 tags393_4 + 0 = (-9557622293800523026574530656000) := by decide +kernel


theorem score393_20 : taggedBlock20 B393 tags393_6 = (50396362327375384320000000000000) := by decide +kernel


theorem score393_21 : fastTagged48 B393 tags393_3 + 0 = (-8139105570927630043204330147200) := by decide +kernel


theorem score393_22 : fastTagged49 B393 tags393_2 + 0 = (3077490799900568008187778240000) := by decide +kernel


theorem score393_23 : taggedBlock23 B393 tags393_6 = (15309119311046668800000000000000) := by decide +kernel


theorem score393_24 : fastTagged51 B393 tags393_2 + 0 = (-974808088100304270717829478400) := by decide +kernel


theorem score393_25 : Erdos23Certificate89H8.block25 B393 = (-22869413014520540160000000000000) := by decide +kernel


theorem score393_26 : taggedBlock26 B393 tags393_6 = (1102166198386545600000000000000) := by decide +kernel


theorem score393_27 : Erdos23Certificate89H8.compressedBlock27 B393 = (-1407297924245283840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked393 : score (Erdos23Enumeration.matrix 8 0x4365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B393 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B393 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B393 x y = Erdos23Certificate89H8Core.B393 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B393 symmetric Erdos23Certificate89H8Core.tags393_2  Erdos23Certificate89H8Core.tags393_3  Erdos23Certificate89H8Core.tags393_4  Erdos23Certificate89H8Core.tags393_6
    Erdos23Certificate89H8Core.tagsOK393_2 Erdos23Certificate89H8Core.labelsOK393_2 Erdos23Certificate89H8Core.tagsOK393_3 Erdos23Certificate89H8Core.labelsOK393_3 Erdos23Certificate89H8Core.tagsOK393_4 Erdos23Certificate89H8Core.labelsOK393_4 Erdos23Certificate89H8Core.tagsOK393_6 Erdos23Certificate89H8Core.labelsOK393_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score393_0, Erdos23Certificate89H8Core.score393_1, Erdos23Certificate89H8Core.score393_2, Erdos23Certificate89H8Core.score393_3, Erdos23Certificate89H8Core.score393_4, Erdos23Certificate89H8Core.score393_5, Erdos23Certificate89H8Core.score393_6, Erdos23Certificate89H8Core.score393_7, Erdos23Certificate89H8Core.score393_8, Erdos23Certificate89H8Core.score393_9, Erdos23Certificate89H8Core.score393_10, Erdos23Certificate89H8Core.score393_11, Erdos23Certificate89H8Core.score393_12, Erdos23Certificate89H8Core.score393_13, Erdos23Certificate89H8Core.score393_14, Erdos23Certificate89H8Core.score393_15, Erdos23Certificate89H8Core.score393_16, Erdos23Certificate89H8Core.score393_17, Erdos23Certificate89H8Core.score393_18, Erdos23Certificate89H8Core.score393_19, Erdos23Certificate89H8Core.score393_20, Erdos23Certificate89H8Core.score393_21, Erdos23Certificate89H8Core.score393_22, Erdos23Certificate89H8Core.score393_23, Erdos23Certificate89H8Core.score393_24, Erdos23Certificate89H8Core.score393_25, Erdos23Certificate89H8Core.score393_26, Erdos23Certificate89H8Core.score393_27]
  decide +kernel

end Erdos23Certificate89H8
