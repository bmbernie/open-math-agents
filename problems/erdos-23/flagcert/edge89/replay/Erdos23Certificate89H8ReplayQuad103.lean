import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B103 : Matrix 8 := fromRows 8 #[6, 201, 81, 34, 36, 152, 6, 34]

def tags103_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK103_2 : checkFootprintTags B103 2 tags103_2 = true := by decide +kernel
theorem labelsOK103_2 : checkTagLabels models2 tags103_2 = true := by decide +kernel

def tags103_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (1, [1, 7, 2]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (1, [1, 7, 4]), (1, [1, 6, 5]), (3, [7, 1, 5]), (3, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (3, [5, 4, 7]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK103_3 : checkFootprintTags B103 3 tags103_3 = true := by decide +kernel
theorem labelsOK103_3 : checkTagLabels models3 tags103_3 = true := by decide +kernel

def tags103_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (13, [0, 1, 7, 2]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (3, [1, 0, 7, 4]), (3, [1, 0, 6, 5]), (13, [1, 7, 5, 0]), (11, [1, 0, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (12, [0, 5, 7, 2]), (3, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [3, 5, 0, 6]), (3, [5, 3, 7, 0]), (0, [0, 3, 6, 7]), (1, [4, 5, 0, 6]), (3, [5, 4, 7, 0]), (0, [0, 4, 6, 7]), (1, [5, 7, 0, 6]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (3, [1, 3, 7, 2]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (12, [1, 2, 4, 7]), (3, [6, 1, 2, 5]), (3, [7, 1, 5, 2]), (13, [1, 6, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (3, [1, 3, 7, 4]), (13, [1, 3, 5, 6]), (30, [1, 5, 3, 7]), (11, [1, 3, 6, 7]), (12, [1, 4, 5, 6]), (13, [5, 7, 1, 4]), (3, [1, 6, 7, 4]), (13, [1, 7, 5, 6]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (1, [2, 4, 3, 7]), (12, [2, 3, 5, 6]), (3, [5, 3, 7, 2]), (1, [2, 6, 3, 7]), (13, [2, 4, 5, 6]), (13, [4, 5, 7, 2]), (3, [2, 4, 6, 7]), (12, [2, 5, 7, 6]), (3, [5, 3, 4, 6]), (11, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (3, [5, 3, 7, 6]), (3, [5, 4, 7, 6])]
theorem tagsOK103_4 : checkFootprintTags B103 4 tags103_4 = true := by decide +kernel
theorem labelsOK103_4 : checkTagLabels models4 tags103_4 = true := by decide +kernel

def tags103_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (1110, [1, 2, 0, 4, 3, 7]), (3298, [1, 2, 3, 5, 0, 6]), (3298, [1, 5, 0, 2, 3, 7]), (1118, [1, 2, 0, 6, 3, 7]), (3298, [2, 1, 4, 5, 0, 6]), (3440, [0, 4, 7, 5, 1, 2]), (1182, [1, 2, 0, 6, 4, 7]), (3298, [1, 2, 7, 5, 0, 6]), (1110, [1, 5, 3, 4, 0, 6]), (1182, [1, 5, 3, 7, 4, 0]), (75, [1, 0, 3, 6, 7, 4]), (1118, [1, 5, 3, 7, 0, 6]), (1110, [1, 5, 7, 4, 0, 6]), (1110, [2, 5, 4, 3, 0, 6]), (1110, [5, 2, 4, 0, 3, 7]), (11, [2, 0, 4, 6, 3, 7]), (1108, [2, 5, 3, 7, 0, 6]), (1110, [2, 5, 4, 7, 0, 6]), (11, [5, 3, 4, 7, 0, 6]), (3440, [1, 2, 5, 4, 3, 6]), (3298, [5, 1, 4, 2, 3, 7]), (1110, [1, 2, 6, 4, 3, 7]), (3298, [1, 5, 6, 2, 3, 7]), (3440, [1, 2, 5, 4, 7, 6]), (1182, [1, 5, 3, 7, 4, 6]), (1110, [5, 2, 4, 6, 3, 7])]
theorem tagsOK103_6 : checkFootprintTags B103 6 tags103_6 = true := by decide +kernel
theorem labelsOK103_6 : checkTagLabels models6 tags103_6 = true := by decide +kernel


theorem score103_0 : Erdos23Certificate89H8.block0 B103 = (-21796682915108344320000000000000) := by decide +kernel


theorem score103_1 : fastTagged1 B103 tags103_4 + 0 = (16907500774076665748505718602240) := by decide +kernel


theorem score103_2 : Erdos23Certificate89H8.independentPairScore B103 + (tg3 B103 tags103_6 + 0) = (0) := by decide +kernel


theorem score103_3 : fastTagged4 B103 tags103_4 + 0 = (272907853720092708993713376000) := by decide +kernel


theorem score103_4 : taggedBlock4 B103 tags103_6 = (0) := by decide +kernel


theorem score103_5 : Erdos23Certificate89H8.block5 B103 = (1464350542795768320000000000000) := by decide +kernel


theorem score103_6 : taggedBlock6 B103 tags103_6 = (0) := by decide +kernel


theorem score103_7 : taggedBlock7 B103 tags103_6 = (41935115540144918636058286080000) := by decide +kernel


theorem score103_8 : fastTagged15 B103 tags103_4 + 0 = (-18205505790281514592276811304960) := by decide +kernel


theorem score103_9 : taggedBlock9 B103 tags103_6 = (0) := by decide +kernel


theorem score103_10 : fastTagged21 B103 tags103_4 + 0 = (-10676553511895470919617779087360) := by decide +kernel


theorem score103_11 : taggedBlock11 B103 tags103_6 = (-13410253260105126788676319776000) := by decide +kernel


theorem score103_12 : taggedBlock12 B103 tags103_6 = (0) := by decide +kernel


theorem score103_13 : fastTagged29 B103 tags103_3 + 0 = (-15679155764124210769021873785600) := by decide +kernel


theorem score103_14 : fastTagged30 B103 tags103_4 + 0 = (-3531764556669955692409949767680) := by decide +kernel


theorem score103_15 : fastTagged31 B103 tags103_4 + 0 = (3938452456939253657022245975040) := by decide +kernel


theorem score103_16 : taggedBlock16 B103 tags103_6 = (6497600638806668160000000000000) := by decide +kernel


theorem score103_17 : fastTagged37 B103 tags103_3 + 0 = (-31491354840432940793991828038400) := by decide +kernel


theorem score103_18 : taggedBlock18 B103 tags103_6 = (27184868385990416640000000000000) := by decide +kernel


theorem score103_19 : fastTagged43 B103 tags103_4 + 0 = (8681335903704176725883815042560) := by decide +kernel


theorem score103_20 : taggedBlock20 B103 tags103_6 = (0) := by decide +kernel


theorem score103_21 : fastTagged48 B103 tags103_3 + 0 = (23295723612489479931516523987200) := by decide +kernel


theorem score103_22 : quadFast49 B103 tags103_2 + 0 = (-6843113167125060691605520704000) := by decide +kernel


theorem score103_23 : taggedBlock23 B103 tags103_6 = (-874806817774095360000000000000) := by decide +kernel


theorem score103_24 : fastTagged51 B103 tags103_2 + 0 = (-1078442767050076763345448345600) := by decide +kernel


theorem score103_25 : Erdos23Certificate89H8.block25 B103 = (-7432594447384947456000000000000) := by decide +kernel


theorem score103_26 : taggedBlock26 B103 tags103_6 = (0) := by decide +kernel


theorem score103_27 : Erdos23Certificate89H8.compressedBlock27 B103 = (721384969912770240000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked103 : score (Erdos23Enumeration.matrix 8 0x4436113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B103 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B103 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B103 x y = Erdos23Certificate89H8Core.B103 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B103 symmetric Erdos23Certificate89H8Core.tags103_2  Erdos23Certificate89H8Core.tags103_3  Erdos23Certificate89H8Core.tags103_4  Erdos23Certificate89H8Core.tags103_6
    Erdos23Certificate89H8Core.tagsOK103_2 Erdos23Certificate89H8Core.labelsOK103_2 Erdos23Certificate89H8Core.tagsOK103_3 Erdos23Certificate89H8Core.labelsOK103_3 Erdos23Certificate89H8Core.tagsOK103_4 Erdos23Certificate89H8Core.labelsOK103_4 Erdos23Certificate89H8Core.tagsOK103_6 Erdos23Certificate89H8Core.labelsOK103_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score103_0, Erdos23Certificate89H8Core.score103_1, Erdos23Certificate89H8Core.score103_2, Erdos23Certificate89H8Core.score103_3, Erdos23Certificate89H8Core.score103_4, Erdos23Certificate89H8Core.score103_5, Erdos23Certificate89H8Core.score103_6, Erdos23Certificate89H8Core.score103_7, Erdos23Certificate89H8Core.score103_8, Erdos23Certificate89H8Core.score103_9, Erdos23Certificate89H8Core.score103_10, Erdos23Certificate89H8Core.score103_11, Erdos23Certificate89H8Core.score103_12, Erdos23Certificate89H8Core.score103_13, Erdos23Certificate89H8Core.score103_14, Erdos23Certificate89H8Core.score103_15, Erdos23Certificate89H8Core.score103_16, Erdos23Certificate89H8Core.score103_17, Erdos23Certificate89H8Core.score103_18, Erdos23Certificate89H8Core.score103_19, Erdos23Certificate89H8Core.score103_20, Erdos23Certificate89H8Core.score103_21, Erdos23Certificate89H8Core.score103_22, Erdos23Certificate89H8Core.score103_23, Erdos23Certificate89H8Core.score103_24, Erdos23Certificate89H8Core.score103_25, Erdos23Certificate89H8Core.score103_26, Erdos23Certificate89H8Core.score103_27]
  decide +kernel

end Erdos23Certificate89H8

