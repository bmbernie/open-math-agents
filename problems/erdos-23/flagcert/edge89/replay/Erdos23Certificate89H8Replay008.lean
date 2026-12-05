import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B8 : Matrix 8 := fromRows 8 #[66, 1, 136, 4, 32, 16, 1, 4]

def tags8_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK8_2 : checkFootprintTags B8 2 tags8_2 = true := by decide +kernel
theorem labelsOK8_2 : checkTagLabels models2 tags8_2 = true := by decide +kernel

def tags8_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (0, [0, 2, 4]), (0, [0, 2, 5]), (1, [0, 6, 2]), (1, [2, 7, 0]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [4, 5, 0]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [2, 7, 1]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (3, [2, 3, 7]), (1, [4, 5, 2]), (0, [2, 4, 6]), (1, [2, 7, 4]), (0, [2, 5, 6]), (1, [2, 7, 5]), (1, [2, 7, 6]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK8_3 : checkFootprintTags B8 3 tags8_3 = true := by decide +kernel
theorem labelsOK8_3 : checkTagLabels models3 tags8_3 = true := by decide +kernel

def tags8_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (1, [0, 1, 2, 4]), (1, [0, 1, 2, 5]), (3, [0, 1, 6, 2]), (12, [0, 2, 7, 1]), (1, [0, 1, 3, 4]), (1, [0, 1, 3, 5]), (3, [0, 1, 6, 3]), (1, [0, 1, 3, 7]), (12, [0, 4, 5, 1]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (3, [0, 1, 6, 5]), (1, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (1, [2, 3, 0, 4]), (1, [2, 3, 0, 5]), (12, [0, 2, 3, 6]), (3, [2, 3, 7, 0]), (1, [4, 5, 0, 2]), (1, [0, 6, 2, 4]), (1, [2, 7, 0, 4]), (1, [0, 6, 2, 5]), (1, [2, 7, 0, 5]), (12, [0, 2, 7, 6]), (1, [4, 5, 0, 3]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (1, [0, 6, 3, 5]), (0, [0, 3, 5, 7]), (1, [0, 6, 3, 7]), (12, [0, 4, 5, 6]), (1, [4, 5, 0, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (3, [2, 3, 7, 1]), (1, [4, 5, 1, 2]), (0, [1, 2, 4, 6]), (1, [2, 7, 1, 4]), (0, [1, 2, 5, 6]), (1, [2, 7, 1, 5]), (1, [2, 7, 1, 6]), (1, [4, 5, 1, 3]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (12, [2, 4, 5, 3]), (1, [2, 3, 4, 6]), (3, [2, 3, 7, 4]), (1, [2, 3, 5, 6]), (3, [2, 3, 7, 5]), (3, [2, 3, 7, 6]), (1, [4, 5, 2, 6]), (12, [2, 4, 5, 7]), (1, [2, 7, 4, 6]), (1, [2, 7, 5, 6]), (1, [4, 5, 3, 6]), (1, [4, 5, 3, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK8_4 : checkFootprintTags B8 4 tags8_4 = true := by decide +kernel
theorem labelsOK8_4 : checkTagLabels models4 tags8_4 = true := by decide +kernel

def tags8_6 : List (RootTag 8) := [(1184, [0, 2, 4, 5, 3, 1]), (76, [0, 2, 3, 1, 6, 4]), (76, [2, 0, 1, 3, 7, 4]), (76, [0, 2, 3, 1, 6, 5]), (76, [2, 0, 1, 3, 7, 5]), (1108, [0, 2, 3, 7, 1, 6]), (76, [0, 4, 5, 1, 6, 2]), (1184, [0, 2, 4, 5, 7, 1]), (76, [0, 2, 7, 1, 6, 4]), (76, [0, 2, 7, 1, 6, 5]), (76, [0, 4, 5, 1, 6, 3]), (12, [0, 4, 5, 1, 3, 7]), (3, [0, 1, 6, 3, 4, 7]), (3, [0, 1, 6, 3, 5, 7]), (76, [0, 4, 5, 1, 6, 7]), (1184, [0, 2, 4, 5, 3, 6]), (76, [2, 4, 5, 3, 7, 0]), (76, [2, 0, 6, 3, 7, 4]), (76, [2, 0, 6, 3, 7, 5]), (1184, [0, 2, 4, 5, 7, 6]), (12, [0, 4, 5, 6, 3, 7]), (12, [2, 4, 5, 3, 1, 6]), (76, [2, 4, 5, 3, 7, 1]), (3, [2, 3, 7, 1, 4, 6]), (3, [2, 3, 7, 1, 5, 6]), (12, [2, 4, 5, 7, 1, 6]), (1, [4, 5, 1, 3, 6, 7]), (76, [2, 4, 5, 3, 7, 6])]
theorem tagsOK8_6 : checkFootprintTags B8 6 tags8_6 = true := by decide +kernel
theorem labelsOK8_6 : checkTagLabels models6 tags8_6 = true := by decide +kernel


theorem score8_0 : Erdos23Certificate89H8.block0 B8 = (42563601283046215680000000000000) := by decide +kernel


theorem score8_1 : fastTagged1 B8 tags8_4 + 0 = (15471538001119820707524478863360) := by decide +kernel


theorem score8_2 : Erdos23Certificate89H8.independentPairScore B8 + (tg3 B8 tags8_6 + 0) = (-19736938835148903878594101248000) := by decide +kernel


theorem score8_3 : fastTagged4 B8 tags8_4 + 0 = (-2912291590204028702818648093440) := by decide +kernel


theorem score8_4 : taggedBlock4 B8 tags8_6 = (0) := by decide +kernel


theorem score8_5 : Erdos23Certificate89H8.block5 B8 = (0) := by decide +kernel


theorem score8_6 : taggedBlock6 B8 tags8_6 = (-69399635739384531049182451584000) := by decide +kernel


theorem score8_7 : taggedBlock7 B8 tags8_6 = (0) := by decide +kernel


theorem score8_8 : fastTagged15 B8 tags8_4 + 0 = (0) := by decide +kernel


theorem score8_9 : taggedBlock9 B8 tags8_6 = (0) := by decide +kernel


theorem score8_10 : fastTagged21 B8 tags8_4 + 0 = (0) := by decide +kernel


theorem score8_11 : taggedBlock11 B8 tags8_6 = (38298592717199451211728384000) := by decide +kernel


theorem score8_12 : taggedBlock12 B8 tags8_6 = (0) := by decide +kernel


theorem score8_13 : fastTagged29 B8 tags8_3 + 0 = (0) := by decide +kernel


theorem score8_14 : fastTagged30 B8 tags8_4 + 0 = (4834855755102661967640863784960) := by decide +kernel


theorem score8_15 : fastTagged31 B8 tags8_4 + 0 = (0) := by decide +kernel


theorem score8_16 : taggedBlock16 B8 tags8_6 = (87606526236434472960000000000000) := by decide +kernel


theorem score8_17 : fastTagged37 B8 tags8_3 + 0 = (-3526019145037166475182315846400) := by decide +kernel


theorem score8_18 : taggedBlock18 B8 tags8_6 = (0) := by decide +kernel


theorem score8_19 : fastTagged43 B8 tags8_4 + 0 = (7450289287655863578400335997440) := by decide +kernel


theorem score8_20 : taggedBlock20 B8 tags8_6 = (0) := by decide +kernel


theorem score8_21 : fastTagged48 B8 tags8_3 + 0 = (-809060061134297017585302470400) := by decide +kernel


theorem score8_22 : fastTagged49 B8 tags8_2 + 0 = (-5185725449702111627705263872000) := by decide +kernel


theorem score8_23 : taggedBlock23 B8 tags8_6 = (0) := by decide +kernel


theorem score8_24 : fastTagged51 B8 tags8_2 + 0 = (422175991130477610191294976000) := by decide +kernel


theorem score8_25 : Erdos23Certificate89H8.block25 B8 = (-68612238205163718912000000000000) := by decide +kernel


theorem score8_26 : taggedBlock26 B8 tags8_6 = (0) := by decide +kernel


theorem score8_27 : Erdos23Certificate89H8.compressedBlock27 B8 = (11647851646659782400000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked8 : score (Erdos23Enumeration.matrix 8 0x80c021) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B8 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B8 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B8 x y = Erdos23Certificate89H8Core.B8 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B8 symmetric Erdos23Certificate89H8Core.tags8_2  Erdos23Certificate89H8Core.tags8_3  Erdos23Certificate89H8Core.tags8_4  Erdos23Certificate89H8Core.tags8_6
    Erdos23Certificate89H8Core.tagsOK8_2 Erdos23Certificate89H8Core.labelsOK8_2 Erdos23Certificate89H8Core.tagsOK8_3 Erdos23Certificate89H8Core.labelsOK8_3 Erdos23Certificate89H8Core.tagsOK8_4 Erdos23Certificate89H8Core.labelsOK8_4 Erdos23Certificate89H8Core.tagsOK8_6 Erdos23Certificate89H8Core.labelsOK8_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score8_0, Erdos23Certificate89H8Core.score8_1, Erdos23Certificate89H8Core.score8_2, Erdos23Certificate89H8Core.score8_3, Erdos23Certificate89H8Core.score8_4, Erdos23Certificate89H8Core.score8_5, Erdos23Certificate89H8Core.score8_6, Erdos23Certificate89H8Core.score8_7, Erdos23Certificate89H8Core.score8_8, Erdos23Certificate89H8Core.score8_9, Erdos23Certificate89H8Core.score8_10, Erdos23Certificate89H8Core.score8_11, Erdos23Certificate89H8Core.score8_12, Erdos23Certificate89H8Core.score8_13, Erdos23Certificate89H8Core.score8_14, Erdos23Certificate89H8Core.score8_15, Erdos23Certificate89H8Core.score8_16, Erdos23Certificate89H8Core.score8_17, Erdos23Certificate89H8Core.score8_18, Erdos23Certificate89H8Core.score8_19, Erdos23Certificate89H8Core.score8_20, Erdos23Certificate89H8Core.score8_21, Erdos23Certificate89H8Core.score8_22, Erdos23Certificate89H8Core.score8_23, Erdos23Certificate89H8Core.score8_24, Erdos23Certificate89H8Core.score8_25, Erdos23Certificate89H8Core.score8_26, Erdos23Certificate89H8Core.score8_27]
  decide +kernel

end Erdos23Certificate89H8
