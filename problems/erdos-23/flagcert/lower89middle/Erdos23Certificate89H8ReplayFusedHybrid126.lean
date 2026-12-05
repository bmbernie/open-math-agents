import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B126 : Matrix 8 := fromRows 8 #[38, 73, 17, 18, 12, 129, 130, 96]

def tags126_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK126_2 : checkFootprintTags B126 2 tags126_2 = true := by decide +kernel
theorem labelsOK126_2 : checkTagLabels models2 tags126_2 = true := by decide +kernel

def tags126_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (3, [5, 0, 7]), (1, [6, 7, 0]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (1, [5, 7, 1]), (3, [6, 1, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (1, [6, 7, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (1, [6, 7, 3]), (0, [4, 5, 6]), (1, [5, 7, 4]), (1, [6, 7, 4]), (3, [7, 5, 6])]
theorem tagsOK126_3 : checkFootprintTags B126 3 tags126_3 = true := by decide +kernel
theorem labelsOK126_3 : checkTagLabels models3 tags126_3 = true := by decide +kernel

def tags126_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (13, [0, 5, 7, 1]), (13, [1, 6, 7, 0]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (12, [0, 6, 7, 2]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (1, [0, 5, 3, 6]), (3, [5, 0, 7, 3]), (1, [6, 7, 0, 3]), (1, [0, 5, 4, 6]), (3, [5, 0, 7, 4]), (1, [6, 7, 0, 4]), (13, [5, 7, 6, 0]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (1, [2, 4, 1, 7]), (1, [1, 6, 2, 5]), (1, [5, 7, 1, 2]), (3, [6, 1, 7, 2]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (3, [1, 3, 6, 5]), (12, [1, 5, 7, 3]), (13, [1, 6, 7, 3]), (1, [1, 6, 4, 5]), (1, [5, 7, 1, 4]), (3, [6, 1, 7, 4]), (13, [6, 7, 5, 1]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (1, [5, 7, 2, 3]), (1, [6, 7, 2, 3]), (1, [2, 4, 5, 6]), (12, [2, 5, 7, 4]), (12, [2, 6, 7, 4]), (3, [7, 5, 6, 2]), (1, [3, 4, 5, 6]), (12, [3, 5, 7, 4]), (12, [3, 6, 7, 4]), (3, [7, 5, 6, 3]), (3, [7, 5, 6, 4])]
theorem tagsOK126_4 : checkFootprintTags B126 4 tags126_4 = true := by decide +kernel
theorem labelsOK126_4 : checkTagLabels models4 tags126_4 = true := by decide +kernel

def tags126_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (236, [0, 3, 4, 2, 1, 7]), (1109, [0, 1, 3, 6, 2, 5]), (1187, [0, 1, 5, 7, 3, 2]), (1187, [1, 0, 6, 7, 2, 3]), (1187, [0, 1, 2, 4, 6, 5]), (1187, [0, 2, 5, 7, 4, 1]), (1196, [2, 6, 1, 0, 7, 4]), (1260, [0, 6, 7, 5, 1, 2]), (1187, [1, 0, 3, 4, 5, 6]), (1196, [3, 5, 0, 1, 7, 4]), (1187, [1, 3, 6, 7, 4, 0]), (1260, [1, 5, 7, 6, 0, 3]), (236, [0, 6, 7, 5, 1, 4]), (86, [0, 4, 2, 3, 5, 6]), (1196, [4, 5, 0, 2, 7, 3]), (1185, [2, 4, 6, 7, 3, 0]), (86, [0, 7, 5, 6, 2, 3]), (1196, [2, 7, 5, 0, 6, 4]), (1185, [5, 7, 3, 4, 6, 0]), (86, [1, 4, 3, 2, 6, 5]), (1185, [3, 4, 5, 7, 2, 1]), (1196, [4, 6, 1, 3, 7, 2]), (86, [1, 7, 6, 5, 3, 2]), (1185, [6, 7, 2, 4, 5, 1]), (1196, [3, 7, 6, 1, 5, 4]), (1108, [4, 7, 5, 6, 2, 3])]
theorem tagsOK126_6 : checkFootprintTags B126 6 tags126_6 = true := by decide +kernel
theorem labelsOK126_6 : checkTagLabels models6 tags126_6 = true := by decide +kernel


theorem score126_0 : Erdos23Certificate89H8.block0 B126 = (-8924626075477432320000000000000) := by decide +kernel


theorem score126_1 : fastTagged1 B126 tags126_4 + 0 = (-14723917860552483854950687008000) := by decide +kernel


theorem score126_2 : Erdos23Certificate89H8.independentPairScore B126 + (tg3 B126 tags126_6 + 0) = (0) := by decide +kernel


theorem score126_3 : fastTagged4 B126 tags126_4 + 0 = (41595825037701841704117492480) := by decide +kernel


theorem score126_4 : taggedBlock4 B126 tags126_6 = (0) := by decide +kernel


theorem score126_5 : Erdos23Certificate89H8.block5 B126 = (0) := by decide +kernel


theorem score126_6 : taggedBlock6 B126 tags126_6 = (0) := by decide +kernel


theorem score126_7 : taggedBlock7 B126 tags126_6 = (0) := by decide +kernel


theorem score126_8 : fastTagged15 B126 tags126_4 + 0 = (0) := by decide +kernel


theorem score126_9 : taggedBlock9 B126 tags126_6 = (-18037114919404124544000000000000) := by decide +kernel


theorem score126_10 : fastTagged21 B126 tags126_4 + 0 = (-1681419664452217313566710028800) := by decide +kernel


theorem score126_11 : taggedBlock11 B126 tags126_6 = (27181527369937751711258443008000) := by decide +kernel


theorem score126_12 : taggedBlock12 B126 tags126_6 = (935739845416374262708397184000) := by decide +kernel


theorem score126_13 : memoGram29 B126 tags126_3 + 0 = (889550180299619012033798400000) := by decide +kernel


theorem score126_14 : fusedGram30 B126 tags126_4 + 0 = (10495579130913400178604779934720) := by decide +kernel


theorem score126_15 : fastTagged31 B126 tags126_4 + 0 = (4787679093170219998102391040000) := by decide +kernel


theorem score126_16 : taggedBlock16 B126 tags126_6 = (-4260328706537483412769808256000) := by decide +kernel


theorem score126_17 : memoGram37 B126 tags126_3 + 0 = (4008332584425381539971772620800) := by decide +kernel


theorem score126_18 : taggedBlock18 B126 tags126_6 = (29388261645009590400000000000000) := by decide +kernel


theorem score126_19 : fastTagged43 B126 tags126_4 + 0 = (-4959688255738614737231501790720) := by decide +kernel


theorem score126_20 : taggedBlock20 B126 tags126_6 = (0) := by decide +kernel


theorem score126_21 : memoGram48 B126 tags126_3 + 0 = (7209919733492488365671367033600) := by decide +kernel


theorem score126_22 : quadFast49 B126 tags126_2 + 0 = (4103221771978000241335964352000) := by decide +kernel


theorem score126_23 : taggedBlock23 B126 tags126_6 = (0) := by decide +kernel


theorem score126_24 : memoGram51 B126 tags126_2 + 0 = (-3307618406341502835343773580800) := by decide +kernel


theorem score126_25 : Erdos23Certificate89H8.block25 B126 = (-24395230123310204928000000000000) := by decide +kernel


theorem score126_26 : taggedBlock26 B126 tags126_6 = (0) := by decide +kernel


theorem score126_27 : Erdos23Certificate89H8.compressedBlock27 B126 = (-8861703845964963840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked126 : score (Erdos23Enumeration.matrix 8 0xc010713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B126 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B126 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B126 x y = Erdos23Certificate89H8Core.B126 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B126 symmetric Erdos23Certificate89H8Core.tags126_2  Erdos23Certificate89H8Core.tags126_3  Erdos23Certificate89H8Core.tags126_4  Erdos23Certificate89H8Core.tags126_6
    Erdos23Certificate89H8Core.tagsOK126_2 Erdos23Certificate89H8Core.labelsOK126_2 Erdos23Certificate89H8Core.tagsOK126_3 Erdos23Certificate89H8Core.labelsOK126_3 Erdos23Certificate89H8Core.tagsOK126_4 Erdos23Certificate89H8Core.labelsOK126_4 Erdos23Certificate89H8Core.tagsOK126_6 Erdos23Certificate89H8Core.labelsOK126_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score126_0, Erdos23Certificate89H8Core.score126_1, Erdos23Certificate89H8Core.score126_2, Erdos23Certificate89H8Core.score126_3, Erdos23Certificate89H8Core.score126_4, Erdos23Certificate89H8Core.score126_5, Erdos23Certificate89H8Core.score126_6, Erdos23Certificate89H8Core.score126_7, Erdos23Certificate89H8Core.score126_8, Erdos23Certificate89H8Core.score126_9, Erdos23Certificate89H8Core.score126_10, Erdos23Certificate89H8Core.score126_11, Erdos23Certificate89H8Core.score126_12, Erdos23Certificate89H8Core.score126_13, Erdos23Certificate89H8Core.score126_14, Erdos23Certificate89H8Core.score126_15, Erdos23Certificate89H8Core.score126_16, Erdos23Certificate89H8Core.score126_17, Erdos23Certificate89H8Core.score126_18, Erdos23Certificate89H8Core.score126_19, Erdos23Certificate89H8Core.score126_20, Erdos23Certificate89H8Core.score126_21, Erdos23Certificate89H8Core.score126_22, Erdos23Certificate89H8Core.score126_23, Erdos23Certificate89H8Core.score126_24, Erdos23Certificate89H8Core.score126_25, Erdos23Certificate89H8Core.score126_26, Erdos23Certificate89H8Core.score126_27]
  decide +kernel

end Erdos23Certificate89H8
