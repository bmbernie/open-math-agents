import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B347 : Matrix 8 := fromRows 8 #[70, 57, 57, 70, 134, 134, 9, 48]

def tags347_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK347_2 : checkFootprintTags B347 2 tags347_2 = true := by decide +kernel
theorem labelsOK347_2 : checkTagLabels models2 tags347_2 = true := by decide +kernel

def tags347_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [4, 7, 0]), (1, [0, 6, 5]), (1, [5, 7, 0]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (3, [4, 1, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (1, [2, 5, 6]), (3, [5, 2, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [4, 7, 3]), (1, [3, 6, 5]), (1, [5, 7, 3]), (1, [3, 6, 7]), (0, [4, 5, 6]), (3, [7, 4, 5]), (1, [4, 7, 6]), (1, [5, 7, 6])]
theorem tagsOK347_3 : checkFootprintTags B347 3 tags347_3 = true := by decide +kernel
theorem labelsOK347_3 : checkTagLabels models3 tags347_3 = true := by decide +kernel

def tags347_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (13, [1, 4, 7, 0]), (13, [0, 1, 5, 6]), (13, [1, 5, 7, 0]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [2, 4, 7, 0]), (13, [0, 2, 5, 6]), (13, [2, 5, 7, 0]), (3, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (1, [4, 7, 0, 3]), (3, [6, 0, 3, 5]), (1, [5, 7, 0, 3]), (3, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (3, [7, 4, 5, 0]), (12, [0, 4, 7, 6]), (12, [0, 5, 7, 6]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (11, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (13, [1, 4, 7, 3]), (13, [1, 3, 6, 5]), (13, [1, 5, 7, 3]), (3, [3, 1, 6, 7]), (3, [1, 4, 5, 6]), (30, [1, 7, 4, 5]), (3, [4, 1, 7, 6]), (3, [5, 1, 7, 6]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (13, [2, 4, 7, 3]), (13, [2, 3, 6, 5]), (13, [2, 5, 7, 3]), (3, [3, 2, 6, 7]), (3, [2, 4, 5, 6]), (30, [2, 7, 4, 5]), (3, [4, 2, 7, 6]), (3, [5, 2, 7, 6]), (1, [3, 6, 4, 5]), (3, [7, 4, 5, 3]), (12, [3, 4, 7, 6]), (12, [3, 5, 7, 6]), (3, [7, 4, 5, 6])]
theorem tagsOK347_4 : checkFootprintTags B347 4 tags347_4 = true := by decide +kernel
theorem labelsOK347_4 : checkTagLabels models4 tags347_4 = true := by decide +kernel

def tags347_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (3302, [1, 2, 4, 7, 0, 3]), (3576, [0, 3, 5, 1, 2, 6]), (3302, [1, 2, 5, 7, 0, 3]), (222, [0, 3, 1, 2, 6, 7]), (3302, [1, 2, 0, 6, 4, 5]), (3576, [1, 2, 7, 4, 5, 0]), (1182, [0, 4, 1, 2, 7, 6]), (1182, [0, 5, 1, 2, 7, 6]), (1118, [1, 6, 0, 3, 4, 5]), (1118, [1, 7, 4, 5, 0, 3]), (3298, [1, 6, 4, 7, 0, 3]), (3298, [1, 6, 5, 7, 0, 3]), (3298, [1, 7, 0, 6, 4, 5]), (1118, [2, 6, 0, 3, 4, 5]), (1118, [2, 7, 4, 5, 0, 3]), (3298, [2, 6, 4, 7, 0, 3]), (3298, [2, 6, 5, 7, 0, 3]), (3298, [2, 7, 0, 6, 4, 5]), (1108, [6, 7, 4, 5, 0, 3]), (3302, [1, 2, 3, 6, 4, 5]), (3576, [1, 2, 7, 4, 5, 3]), (1182, [3, 4, 1, 2, 7, 6]), (1182, [3, 5, 1, 2, 7, 6]), (222, [4, 5, 1, 2, 7, 6]), (3298, [1, 7, 3, 6, 4, 5]), (3298, [2, 7, 3, 6, 4, 5])]
theorem tagsOK347_6 : checkFootprintTags B347 6 tags347_6 = true := by decide +kernel
theorem labelsOK347_6 : checkTagLabels models6 tags347_6 = true := by decide +kernel


theorem score347_0 : Erdos23Certificate89H8.block0 B347 = (-47540796594370168320000000000000) := by decide +kernel


theorem score347_1 : fastTagged1 B347 tags347_4 + 0 = (-56250067209965238335799586867200) := by decide +kernel


theorem score347_2 : Erdos23Certificate89H8.independentPairScore B347 + (tg3 B347 tags347_6 + 0) = (0) := by decide +kernel


theorem score347_3 : fastTagged4 B347 tags347_4 + 0 = (1622673343641778415233847314560) := by decide +kernel


theorem score347_4 : taggedBlock4 B347 tags347_6 = (-50171581402939031904285234048000) := by decide +kernel


theorem score347_5 : Erdos23Certificate89H8.block5 B347 = (-2489888970073612800000000000000) := by decide +kernel


theorem score347_6 : taggedBlock6 B347 tags347_6 = (933953742786861245298769920000) := by decide +kernel


theorem score347_7 : taggedBlock7 B347 tags347_6 = (0) := by decide +kernel


theorem score347_8 : fastTagged15 B347 tags347_4 + 0 = (-19572656462291390364725086033920) := by decide +kernel


theorem score347_9 : taggedBlock9 B347 tags347_6 = (0) := by decide +kernel


theorem score347_10 : fastTagged21 B347 tags347_4 + 0 = (270414438820580124177369292800) := by decide +kernel


theorem score347_11 : taggedBlock11 B347 tags347_6 = (222985270639009204178835983616000) := by decide +kernel


theorem score347_12 : taggedBlock12 B347 tags347_6 = (-35079142953201177600000000000000) := by decide +kernel


theorem score347_13 : fastTagged29 B347 tags347_3 + 0 = (-4021589543409634275664989465600) := by decide +kernel


theorem score347_14 : fastTagged30 B347 tags347_4 + 0 = (3488249361671705481822909020160) := by decide +kernel


theorem score347_15 : fastTagged31 B347 tags347_4 + 0 = (4676410462947740946789478272000) := by decide +kernel


theorem score347_16 : taggedBlock16 B347 tags347_6 = (-779249551312995840000000000000) := by decide +kernel


theorem score347_17 : fastTagged37 B347 tags347_3 + 0 = (-1405543997328345204117675148800) := by decide +kernel


theorem score347_18 : taggedBlock18 B347 tags347_6 = (0) := by decide +kernel


theorem score347_19 : fastTagged43 B347 tags347_4 + 0 = (33265553544003786020738267973120) := by decide +kernel


theorem score347_20 : taggedBlock20 B347 tags347_6 = (-6476646127672385280000000000000) := by decide +kernel


theorem score347_21 : fastTagged48 B347 tags347_3 + 0 = (-2328627005601802190825325139200) := by decide +kernel


theorem score347_22 : fastTagged49 B347 tags347_2 + 0 = (-3532396624814032447506870528000) := by decide +kernel


theorem score347_23 : taggedBlock23 B347 tags347_6 = (-1749613635548190720000000000000) := by decide +kernel


theorem score347_24 : fastTagged51 B347 tags347_2 + 0 = (-160861806602796891457035878400) := by decide +kernel


theorem score347_25 : Erdos23Certificate89H8.block25 B347 = (-36103836156500496384000000000000) := by decide +kernel


theorem score347_26 : taggedBlock26 B347 tags347_6 = (0) := by decide +kernel


theorem score347_27 : Erdos23Certificate89H8.compressedBlock27 B347 = (309113278627950720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked347 : score (Erdos23Enumeration.matrix 8 0x60499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B347 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B347 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B347 x y = Erdos23Certificate89H8Core.B347 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B347 symmetric Erdos23Certificate89H8Core.tags347_2  Erdos23Certificate89H8Core.tags347_3  Erdos23Certificate89H8Core.tags347_4  Erdos23Certificate89H8Core.tags347_6
    Erdos23Certificate89H8Core.tagsOK347_2 Erdos23Certificate89H8Core.labelsOK347_2 Erdos23Certificate89H8Core.tagsOK347_3 Erdos23Certificate89H8Core.labelsOK347_3 Erdos23Certificate89H8Core.tagsOK347_4 Erdos23Certificate89H8Core.labelsOK347_4 Erdos23Certificate89H8Core.tagsOK347_6 Erdos23Certificate89H8Core.labelsOK347_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score347_0, Erdos23Certificate89H8Core.score347_1, Erdos23Certificate89H8Core.score347_2, Erdos23Certificate89H8Core.score347_3, Erdos23Certificate89H8Core.score347_4, Erdos23Certificate89H8Core.score347_5, Erdos23Certificate89H8Core.score347_6, Erdos23Certificate89H8Core.score347_7, Erdos23Certificate89H8Core.score347_8, Erdos23Certificate89H8Core.score347_9, Erdos23Certificate89H8Core.score347_10, Erdos23Certificate89H8Core.score347_11, Erdos23Certificate89H8Core.score347_12, Erdos23Certificate89H8Core.score347_13, Erdos23Certificate89H8Core.score347_14, Erdos23Certificate89H8Core.score347_15, Erdos23Certificate89H8Core.score347_16, Erdos23Certificate89H8Core.score347_17, Erdos23Certificate89H8Core.score347_18, Erdos23Certificate89H8Core.score347_19, Erdos23Certificate89H8Core.score347_20, Erdos23Certificate89H8Core.score347_21, Erdos23Certificate89H8Core.score347_22, Erdos23Certificate89H8Core.score347_23, Erdos23Certificate89H8Core.score347_24, Erdos23Certificate89H8Core.score347_25, Erdos23Certificate89H8Core.score347_26, Erdos23Certificate89H8Core.score347_27]
  decide +kernel

end Erdos23Certificate89H8
