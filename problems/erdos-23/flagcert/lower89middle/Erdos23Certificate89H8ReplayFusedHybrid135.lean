import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B135 : Matrix 8 := fromRows 8 #[38, 73, 145, 18, 12, 65, 34, 4]

def tags135_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK135_2 : checkFootprintTags B135 2 tags135_2 = true := by decide +kernel
theorem labelsOK135_2 : checkTagLabels models2 tags135_2 = true := by decide +kernel

def tags135_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [2, 7, 1]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [6, 1, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 7, 3]), (1, [2, 4, 5]), (1, [2, 4, 6]), (3, [2, 4, 7]), (1, [5, 6, 2]), (1, [2, 7, 5]), (1, [2, 7, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK135_3 : checkFootprintTags B135 3 tags135_3 = true := by decide +kernel
theorem labelsOK135_3 : checkTagLabels models3 tags135_3 = true := by decide +kernel

def tags135_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (30, [0, 6, 1, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (3, [2, 0, 7, 3]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (13, [0, 2, 7, 5]), (3, [2, 0, 7, 6]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (3, [5, 0, 6, 3]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 6, 4]), (1, [0, 5, 4, 7]), (0, [0, 4, 6, 7]), (3, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (12, [1, 2, 7, 3]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (3, [2, 4, 7, 1]), (3, [6, 1, 5, 2]), (1, [2, 7, 1, 5]), (12, [1, 2, 7, 6]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 6, 5, 3]), (1, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (3, [6, 1, 5, 4]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (3, [6, 1, 5, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (13, [2, 4, 3, 7]), (1, [5, 6, 2, 3]), (1, [2, 7, 3, 5]), (1, [2, 7, 3, 6]), (12, [2, 5, 6, 4]), (3, [2, 4, 7, 5]), (3, [2, 4, 7, 6]), (12, [2, 5, 6, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK135_4 : checkFootprintTags B135 4 tags135_4 = true := by decide +kernel
theorem labelsOK135_4 : checkTagLabels models4 tags135_4 = true := by decide +kernel

def tags135_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (1260, [2, 1, 3, 4, 0, 7]), (1197, [0, 1, 6, 5, 3, 2]), (1187, [0, 1, 2, 7, 3, 5]), (1110, [1, 2, 0, 7, 3, 6]), (3298, [0, 6, 2, 4, 1, 5]), (1109, [0, 2, 4, 7, 1, 5]), (1110, [2, 1, 0, 6, 4, 7]), (3298, [0, 6, 2, 7, 1, 5]), (3298, [1, 5, 3, 4, 0, 6]), (86, [0, 3, 1, 4, 5, 7]), (77, [1, 3, 4, 0, 6, 7]), (94, [1, 5, 0, 6, 3, 7]), (30, [0, 6, 1, 5, 4, 7]), (1196, [4, 5, 0, 2, 6, 3]), (1187, [2, 0, 4, 3, 5, 7]), (77, [2, 4, 3, 0, 7, 6]), (86, [2, 5, 0, 6, 7, 3]), (1110, [2, 5, 0, 6, 4, 7]), (76, [5, 3, 4, 0, 6, 7]), (1196, [4, 6, 1, 3, 5, 2]), (86, [2, 3, 4, 1, 7, 5]), (1196, [1, 2, 4, 3, 7, 6]), (1185, [1, 6, 2, 7, 5, 3]), (1108, [2, 6, 1, 5, 4, 7]), (86, [3, 6, 1, 5, 4, 7]), (1185, [2, 4, 5, 6, 3, 7])]
theorem tagsOK135_6 : checkFootprintTags B135 6 tags135_6 = true := by decide +kernel
theorem labelsOK135_6 : checkTagLabels models6 tags135_6 = true := by decide +kernel


theorem score135_0 : Erdos23Certificate89H8.block0 B135 = (-8924626075477432320000000000000) := by decide +kernel


theorem score135_1 : fastTagged1 B135 tags135_4 + 0 = (7742914184978248326461591019840) := by decide +kernel


theorem score135_2 : Erdos23Certificate89H8.independentPairScore B135 + (tg3 B135 tags135_6 + 0) = (0) := by decide +kernel


theorem score135_3 : fastTagged4 B135 tags135_4 + 0 = (-208656138019115234036513897280) := by decide +kernel


theorem score135_4 : taggedBlock4 B135 tags135_6 = (0) := by decide +kernel


theorem score135_5 : Erdos23Certificate89H8.block5 B135 = (-228210474201937920000000000000) := by decide +kernel


theorem score135_6 : taggedBlock6 B135 tags135_6 = (0) := by decide +kernel


theorem score135_7 : taggedBlock7 B135 tags135_6 = (0) := by decide +kernel


theorem score135_8 : fastTagged15 B135 tags135_4 + 0 = (111402219824103703649603581440) := by decide +kernel


theorem score135_9 : taggedBlock9 B135 tags135_6 = (-20408006331639954720000000000000) := by decide +kernel


theorem score135_10 : fastTagged21 B135 tags135_4 + 0 = (-8228311444106306011192948220160) := by decide +kernel


theorem score135_11 : taggedBlock11 B135 tags135_6 = (10185053725219827530204339904000) := by decide +kernel


theorem score135_12 : taggedBlock12 B135 tags135_6 = (381050251611435826042347648000) := by decide +kernel


theorem score135_13 : memoGram29 B135 tags135_3 + 0 = (3588246750293784449979798412800) := by decide +kernel


theorem score135_14 : fusedGram30 B135 tags135_4 + 0 = (1256524460341742713330180984320) := by decide +kernel


theorem score135_15 : fastTagged31 B135 tags135_4 + 0 = (-796865624899593963090236133120) := by decide +kernel


theorem score135_16 : taggedBlock16 B135 tags135_6 = (-2092708319159539278918239904000) := by decide +kernel


theorem score135_17 : memoGram37 B135 tags135_3 + 0 = (3913515256227182894254820515200) := by decide +kernel


theorem score135_18 : taggedBlock18 B135 tags135_6 = (17240661538361553600000000000000) := by decide +kernel


theorem score135_19 : fastTagged43 B135 tags135_4 + 0 = (-2988041445297148757027473670400) := by decide +kernel


theorem score135_20 : taggedBlock20 B135 tags135_6 = (1181200509989660160000000000000) := by decide +kernel


theorem score135_21 : memoGram48 B135 tags135_3 + 0 = (1778886026647615002855398707200) := by decide +kernel


theorem score135_22 : quadFast49 B135 tags135_2 + 0 = (2743946050494913032720631680000) := by decide +kernel


theorem score135_23 : taggedBlock23 B135 tags135_6 = (0) := by decide +kernel


theorem score135_24 : memoGram51 B135 tags135_2 + 0 = (-301447639864523253936032352000) := by decide +kernel


theorem score135_25 : Erdos23Certificate89H8.block25 B135 = (-6850634259726157824000000000000) := by decide +kernel


theorem score135_26 : taggedBlock26 B135 tags135_6 = (0) := by decide +kernel


theorem score135_27 : Erdos23Certificate89H8.compressedBlock27 B135 = (784630028028147840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked135 : score (Erdos23Enumeration.matrix 8 0x910713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B135 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B135 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B135 x y = Erdos23Certificate89H8Core.B135 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B135 symmetric Erdos23Certificate89H8Core.tags135_2  Erdos23Certificate89H8Core.tags135_3  Erdos23Certificate89H8Core.tags135_4  Erdos23Certificate89H8Core.tags135_6
    Erdos23Certificate89H8Core.tagsOK135_2 Erdos23Certificate89H8Core.labelsOK135_2 Erdos23Certificate89H8Core.tagsOK135_3 Erdos23Certificate89H8Core.labelsOK135_3 Erdos23Certificate89H8Core.tagsOK135_4 Erdos23Certificate89H8Core.labelsOK135_4 Erdos23Certificate89H8Core.tagsOK135_6 Erdos23Certificate89H8Core.labelsOK135_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score135_0, Erdos23Certificate89H8Core.score135_1, Erdos23Certificate89H8Core.score135_2, Erdos23Certificate89H8Core.score135_3, Erdos23Certificate89H8Core.score135_4, Erdos23Certificate89H8Core.score135_5, Erdos23Certificate89H8Core.score135_6, Erdos23Certificate89H8Core.score135_7, Erdos23Certificate89H8Core.score135_8, Erdos23Certificate89H8Core.score135_9, Erdos23Certificate89H8Core.score135_10, Erdos23Certificate89H8Core.score135_11, Erdos23Certificate89H8Core.score135_12, Erdos23Certificate89H8Core.score135_13, Erdos23Certificate89H8Core.score135_14, Erdos23Certificate89H8Core.score135_15, Erdos23Certificate89H8Core.score135_16, Erdos23Certificate89H8Core.score135_17, Erdos23Certificate89H8Core.score135_18, Erdos23Certificate89H8Core.score135_19, Erdos23Certificate89H8Core.score135_20, Erdos23Certificate89H8Core.score135_21, Erdos23Certificate89H8Core.score135_22, Erdos23Certificate89H8Core.score135_23, Erdos23Certificate89H8Core.score135_24, Erdos23Certificate89H8Core.score135_25, Erdos23Certificate89H8Core.score135_26, Erdos23Certificate89H8Core.score135_27]
  decide +kernel

end Erdos23Certificate89H8
