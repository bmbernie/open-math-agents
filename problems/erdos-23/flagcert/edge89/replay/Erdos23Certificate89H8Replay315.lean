import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B315 : Matrix 8 := fromRows 8 #[6, 57, 25, 6, 6, 2, 0, 0]

def tags315_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK315_2 : checkFootprintTags B315 2 tags315_2 = true := by decide +kernel
theorem labelsOK315_2 : checkTagLabels models2 tags315_2 = true := by decide +kernel

def tags315_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK315_3 : checkFootprintTags B315 3 tags315_3 = true := by decide +kernel
theorem labelsOK315_3 : checkTagLabels models3 tags315_3 = true := by decide +kernel

def tags315_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (13, [1, 4, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (1, [1, 5, 2, 6]), (1, [1, 5, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (3, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK315_4 : checkFootprintTags B315 4 tags315_4 = true := by decide +kernel
theorem labelsOK315_4 : checkTagLabels models4 tags315_4 = true := by decide +kernel

def tags315_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (94, [1, 2, 0, 3, 5, 6]), (94, [1, 2, 0, 3, 5, 7]), (30, [0, 3, 1, 2, 6, 7]), (94, [1, 2, 0, 4, 5, 6]), (94, [1, 2, 0, 4, 5, 7]), (30, [0, 4, 1, 2, 6, 7]), (13, [0, 1, 5, 2, 6, 7]), (75, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (11, [1, 0, 3, 4, 6, 7]), (11, [1, 0, 3, 5, 6, 7]), (11, [1, 0, 4, 5, 6, 7]), (11, [2, 0, 3, 4, 5, 6]), (11, [2, 0, 3, 4, 5, 7]), (11, [2, 0, 3, 4, 6, 7]), (3, [2, 0, 3, 5, 6, 7]), (3, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (94, [1, 2, 3, 4, 5, 6]), (94, [1, 2, 3, 4, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (13, [1, 3, 2, 5, 6, 7]), (13, [1, 4, 2, 5, 6, 7]), (11, [1, 3, 4, 5, 6, 7]), (3, [2, 3, 4, 5, 6, 7])]
theorem tagsOK315_6 : checkFootprintTags B315 6 tags315_6 = true := by decide +kernel
theorem labelsOK315_6 : checkTagLabels models6 tags315_6 = true := by decide +kernel


theorem score315_0 : Erdos23Certificate89H8.block0 B315 = (16819487603784391680000000000000) := by decide +kernel


theorem score315_1 : fastTagged1 B315 tags315_4 + 0 = (0) := by decide +kernel


theorem score315_2 : Erdos23Certificate89H8.independentPairScore B315 + (tg3 B315 tags315_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score315_3 : fastTagged4 B315 tags315_4 + 0 = (7085323849857729865019405248320) := by decide +kernel


theorem score315_4 : taggedBlock4 B315 tags315_6 = (0) := by decide +kernel


theorem score315_5 : Erdos23Certificate89H8.block5 B315 = (-1506905222270152320000000000000) := by decide +kernel


theorem score315_6 : taggedBlock6 B315 tags315_6 = (4730072604431601759061004352000) := by decide +kernel


theorem score315_7 : taggedBlock7 B315 tags315_6 = (0) := by decide +kernel


theorem score315_8 : fastTagged15 B315 tags315_4 + 0 = (5041712932191452139085340760960) := by decide +kernel


theorem score315_9 : taggedBlock9 B315 tags315_6 = (-3129882001313538240000000000000) := by decide +kernel


theorem score315_10 : fastTagged21 B315 tags315_4 + 0 = (22130169270910352984532092175360) := by decide +kernel


theorem score315_11 : taggedBlock11 B315 tags315_6 = (3201403210885313280000000000000) := by decide +kernel


theorem score315_12 : taggedBlock12 B315 tags315_6 = (0) := by decide +kernel


theorem score315_13 : fastTagged29 B315 tags315_3 + 0 = (576676268374627552458779020800) := by decide +kernel


theorem score315_14 : fastTagged30 B315 tags315_4 + 0 = (-6855249509323554989887896637440) := by decide +kernel


theorem score315_15 : fastTagged31 B315 tags315_4 + 0 = (-13936192368216150123937469352960) := by decide +kernel


theorem score315_16 : taggedBlock16 B315 tags315_6 = (-4268645224048054080000000000000) := by decide +kernel


theorem score315_17 : fastTagged37 B315 tags315_3 + 0 = (40481736630355805290773313939200) := by decide +kernel


theorem score315_18 : taggedBlock18 B315 tags315_6 = (3872211699675654720000000000000) := by decide +kernel


theorem score315_19 : fastTagged43 B315 tags315_4 + 0 = (-17803499513163964847511097236480) := by decide +kernel


theorem score315_20 : taggedBlock20 B315 tags315_6 = (-40235478791084881920000000000000) := by decide +kernel


theorem score315_21 : fastTagged48 B315 tags315_3 + 0 = (17965892819250380712480593990400) := by decide +kernel


theorem score315_22 : fastTagged49 B315 tags315_2 + 0 = (2096941994213520245025902976000) := by decide +kernel


theorem score315_23 : taggedBlock23 B315 tags315_6 = (0) := by decide +kernel


theorem score315_24 : fastTagged51 B315 tags315_2 + 0 = (-316668274473779756321319187200) := by decide +kernel


theorem score315_25 : Erdos23Certificate89H8.block25 B315 = (34095807028739998080000000000000) := by decide +kernel


theorem score315_26 : taggedBlock26 B315 tags315_6 = (0) := by decide +kernel


theorem score315_27 : Erdos23Certificate89H8.compressedBlock27 B315 = (-13011714449786384640000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked315 : score (Erdos23Enumeration.matrix 8 0x9b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B315 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B315 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B315 x y = Erdos23Certificate89H8Core.B315 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B315 symmetric Erdos23Certificate89H8Core.tags315_2  Erdos23Certificate89H8Core.tags315_3  Erdos23Certificate89H8Core.tags315_4  Erdos23Certificate89H8Core.tags315_6
    Erdos23Certificate89H8Core.tagsOK315_2 Erdos23Certificate89H8Core.labelsOK315_2 Erdos23Certificate89H8Core.tagsOK315_3 Erdos23Certificate89H8Core.labelsOK315_3 Erdos23Certificate89H8Core.tagsOK315_4 Erdos23Certificate89H8Core.labelsOK315_4 Erdos23Certificate89H8Core.tagsOK315_6 Erdos23Certificate89H8Core.labelsOK315_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score315_0, Erdos23Certificate89H8Core.score315_1, Erdos23Certificate89H8Core.score315_2, Erdos23Certificate89H8Core.score315_3, Erdos23Certificate89H8Core.score315_4, Erdos23Certificate89H8Core.score315_5, Erdos23Certificate89H8Core.score315_6, Erdos23Certificate89H8Core.score315_7, Erdos23Certificate89H8Core.score315_8, Erdos23Certificate89H8Core.score315_9, Erdos23Certificate89H8Core.score315_10, Erdos23Certificate89H8Core.score315_11, Erdos23Certificate89H8Core.score315_12, Erdos23Certificate89H8Core.score315_13, Erdos23Certificate89H8Core.score315_14, Erdos23Certificate89H8Core.score315_15, Erdos23Certificate89H8Core.score315_16, Erdos23Certificate89H8Core.score315_17, Erdos23Certificate89H8Core.score315_18, Erdos23Certificate89H8Core.score315_19, Erdos23Certificate89H8Core.score315_20, Erdos23Certificate89H8Core.score315_21, Erdos23Certificate89H8Core.score315_22, Erdos23Certificate89H8Core.score315_23, Erdos23Certificate89H8Core.score315_24, Erdos23Certificate89H8Core.score315_25, Erdos23Certificate89H8Core.score315_26, Erdos23Certificate89H8Core.score315_27]
  decide +kernel

end Erdos23Certificate89H8
