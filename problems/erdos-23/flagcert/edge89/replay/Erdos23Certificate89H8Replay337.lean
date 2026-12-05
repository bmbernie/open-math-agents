import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B337 : Matrix 8 := fromRows 8 #[134, 121, 121, 6, 6, 6, 6, 1]

def tags337_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK337_2 : checkFootprintTags B337 2 tags337_2 = true := by decide +kernel
theorem labelsOK337_2 : checkTagLabels models2 tags337_2 = true := by decide +kernel

def tags337_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 7, 3]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (1, [0, 7, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK337_3 : checkFootprintTags B337 3 tags337_3 = true := by decide +kernel
theorem labelsOK337_3 : checkTagLabels models3 tags337_3 = true := by decide +kernel

def tags337_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (13, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (13, [0, 1, 5, 7]), (13, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (13, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (11, [2, 0, 5, 6]), (13, [0, 2, 5, 7]), (13, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (1, [0, 7, 3, 4]), (0, [0, 3, 5, 6]), (1, [0, 7, 3, 5]), (1, [0, 7, 3, 6]), (0, [0, 4, 5, 6]), (1, [0, 7, 4, 5]), (1, [0, 7, 4, 6]), (1, [0, 7, 5, 6]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (30, [1, 2, 3, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (30, [1, 2, 5, 6]), (3, [5, 1, 2, 7]), (3, [6, 1, 2, 7]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (3, [1, 4, 6, 7]), (3, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (11, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (3, [2, 3, 6, 7]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK337_4 : checkFootprintTags B337 4 tags337_4 = true := by decide +kernel
theorem labelsOK337_4 : checkTagLabels models4 tags337_4 = true := by decide +kernel

def tags337_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3294, [1, 2, 0, 3, 4, 6]), (3302, [1, 2, 0, 7, 3, 4]), (3294, [1, 2, 0, 3, 5, 6]), (3302, [1, 2, 0, 7, 3, 5]), (3302, [1, 2, 0, 7, 3, 6]), (3294, [1, 2, 0, 4, 5, 6]), (3302, [1, 2, 0, 7, 4, 5]), (3302, [1, 2, 0, 7, 4, 6]), (3302, [1, 2, 0, 7, 5, 6]), (1099, [1, 0, 3, 4, 5, 6]), (1101, [1, 0, 7, 3, 4, 5]), (1101, [1, 0, 7, 3, 4, 6]), (1101, [1, 0, 7, 3, 5, 6]), (1101, [1, 0, 7, 4, 5, 6]), (1099, [2, 0, 3, 4, 5, 6]), (1101, [2, 0, 7, 3, 4, 5]), (1101, [2, 0, 7, 3, 4, 6]), (1101, [2, 0, 7, 3, 5, 6]), (1101, [2, 0, 7, 4, 5, 6]), (1, [0, 7, 3, 4, 5, 6]), (3294, [1, 2, 3, 4, 5, 6]), (222, [1, 2, 3, 4, 5, 7]), (222, [1, 2, 3, 4, 6, 7]), (222, [1, 2, 3, 5, 6, 7]), (222, [1, 2, 4, 5, 6, 7]), (75, [1, 3, 4, 5, 6, 7]), (75, [2, 3, 4, 5, 6, 7])]
theorem tagsOK337_6 : checkFootprintTags B337 6 tags337_6 = true := by decide +kernel
theorem labelsOK337_6 : checkTagLabels models6 tags337_6 = true := by decide +kernel


theorem score337_0 : Erdos23Certificate89H8.block0 B337 = (-34668739754739256320000000000000) := by decide +kernel


theorem score337_1 : fastTagged1 B337 tags337_4 + 0 = (0) := by decide +kernel


theorem score337_2 : Erdos23Certificate89H8.independentPairScore B337 + (tg3 B337 tags337_6 + 0) = (0) := by decide +kernel


theorem score337_3 : fastTagged4 B337 tags337_4 + 0 = (-9541783887485089381343472695040) := by decide +kernel


theorem score337_4 : taggedBlock4 B337 tags337_6 = (0) := by decide +kernel


theorem score337_5 : Erdos23Certificate89H8.block5 B337 = (-1590586309218170880000000000000) := by decide +kernel


theorem score337_6 : taggedBlock6 B337 tags337_6 = (-36576314608437210188608266240000) := by decide +kernel


theorem score337_7 : taggedBlock7 B337 tags337_6 = (0) := by decide +kernel


theorem score337_8 : fastTagged15 B337 tags337_4 + 0 = (-30586977858326474969195848565760) := by decide +kernel


theorem score337_9 : taggedBlock9 B337 tags337_6 = (0) := by decide +kernel


theorem score337_10 : fastTagged21 B337 tags337_4 + 0 = (28803743924891370681876644044800) := by decide +kernel


theorem score337_11 : taggedBlock11 B337 tags337_6 = (-20045367092381178240000000000000) := by decide +kernel


theorem score337_12 : taggedBlock12 B337 tags337_6 = (-54806788004210161920000000000000) := by decide +kernel


theorem score337_13 : fastTagged29 B337 tags337_3 + 0 = (4593564614979814661987636390400) := by decide +kernel


theorem score337_14 : fastTagged30 B337 tags337_4 + 0 = (24566565600296327519926233246720) := by decide +kernel


theorem score337_15 : fastTagged31 B337 tags337_4 + 0 = (76778262577497644606066938997760) := by decide +kernel


theorem score337_16 : taggedBlock16 B337 tags337_6 = (0) := by decide +kernel


theorem score337_17 : fastTagged37 B337 tags337_3 + 0 = (-7185051448648239039251548262400) := by decide +kernel


theorem score337_18 : taggedBlock18 B337 tags337_6 = (-32127843865406002560000000000000) := by decide +kernel


theorem score337_19 : fastTagged43 B337 tags337_4 + 0 = (-7974211027358693116345021885440) := by decide +kernel


theorem score337_20 : taggedBlock20 B337 tags337_6 = (40523324512660577280000000000000) := by decide +kernel


theorem score337_21 : fastTagged48 B337 tags337_3 + 0 = (23668533313656150515246792064000) := by decide +kernel


theorem score337_22 : fastTagged49 B337 tags337_2 + 0 = (-1111207807055532131184298752000) := by decide +kernel


theorem score337_23 : taggedBlock23 B337 tags337_6 = (0) := by decide +kernel


theorem score337_24 : fastTagged51 B337 tags337_2 + 0 = (1233677115128836330054759641600) := by decide +kernel


theorem score337_25 : Erdos23Certificate89H8.block25 B337 = (15279747777792900864000000000000) := by decide +kernel


theorem score337_26 : taggedBlock26 B337 tags337_6 = (3400969983592769280000000000000) := by decide +kernel


theorem score337_27 : Erdos23Certificate89H8.compressedBlock27 B337 = (-6500065875410701440000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked337 : score (Erdos23Enumeration.matrix 8 0x2319b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B337 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B337 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B337 x y = Erdos23Certificate89H8Core.B337 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B337 symmetric Erdos23Certificate89H8Core.tags337_2  Erdos23Certificate89H8Core.tags337_3  Erdos23Certificate89H8Core.tags337_4  Erdos23Certificate89H8Core.tags337_6
    Erdos23Certificate89H8Core.tagsOK337_2 Erdos23Certificate89H8Core.labelsOK337_2 Erdos23Certificate89H8Core.tagsOK337_3 Erdos23Certificate89H8Core.labelsOK337_3 Erdos23Certificate89H8Core.tagsOK337_4 Erdos23Certificate89H8Core.labelsOK337_4 Erdos23Certificate89H8Core.tagsOK337_6 Erdos23Certificate89H8Core.labelsOK337_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score337_0, Erdos23Certificate89H8Core.score337_1, Erdos23Certificate89H8Core.score337_2, Erdos23Certificate89H8Core.score337_3, Erdos23Certificate89H8Core.score337_4, Erdos23Certificate89H8Core.score337_5, Erdos23Certificate89H8Core.score337_6, Erdos23Certificate89H8Core.score337_7, Erdos23Certificate89H8Core.score337_8, Erdos23Certificate89H8Core.score337_9, Erdos23Certificate89H8Core.score337_10, Erdos23Certificate89H8Core.score337_11, Erdos23Certificate89H8Core.score337_12, Erdos23Certificate89H8Core.score337_13, Erdos23Certificate89H8Core.score337_14, Erdos23Certificate89H8Core.score337_15, Erdos23Certificate89H8Core.score337_16, Erdos23Certificate89H8Core.score337_17, Erdos23Certificate89H8Core.score337_18, Erdos23Certificate89H8Core.score337_19, Erdos23Certificate89H8Core.score337_20, Erdos23Certificate89H8Core.score337_21, Erdos23Certificate89H8Core.score337_22, Erdos23Certificate89H8Core.score337_23, Erdos23Certificate89H8Core.score337_24, Erdos23Certificate89H8Core.score337_25, Erdos23Certificate89H8Core.score337_26, Erdos23Certificate89H8Core.score337_27]
  decide +kernel

end Erdos23Certificate89H8
