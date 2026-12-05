import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B321 : Matrix 8 := fromRows 8 #[6, 57, 89, 6, 6, 130, 4, 32]

def tags321_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK321_2 : checkFootprintTags B321 2 tags321_2 = true := by decide +kernel
theorem labelsOK321_2 : checkTagLabels models2 tags321_2 = true := by decide +kernel

def tags321_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK321_3 : checkFootprintTags B321 3 tags321_3 = true := by decide +kernel
theorem labelsOK321_3 : checkTagLabels models3 tags321_3 = true := by decide +kernel

def tags321_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [1, 0, 5, 6]), (13, [1, 5, 7, 0]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (12, [0, 5, 7, 2]), (3, [2, 0, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (1, [5, 7, 0, 3]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (1, [5, 7, 0, 4]), (0, [0, 4, 6, 7]), (1, [5, 7, 0, 6]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (13, [2, 3, 1, 6]), (3, [3, 1, 2, 7]), (13, [1, 4, 2, 5]), (13, [2, 4, 1, 6]), (3, [4, 1, 2, 7]), (12, [1, 2, 6, 5]), (3, [5, 1, 7, 2]), (1, [2, 6, 1, 7]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (13, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (3, [1, 4, 5, 6]), (13, [1, 5, 7, 4]), (1, [1, 4, 6, 7]), (3, [5, 1, 7, 6]), (3, [2, 3, 4, 5]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 6, 5]), (12, [2, 5, 7, 3]), (3, [2, 3, 6, 7]), (3, [2, 4, 6, 5]), (12, [2, 5, 7, 4]), (3, [2, 4, 6, 7]), (12, [2, 5, 7, 6]), (0, [3, 4, 5, 6]), (1, [5, 7, 3, 4]), (0, [3, 4, 6, 7]), (1, [5, 7, 3, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK321_4 : checkFootprintTags B321 4 tags321_4 = true := by decide +kernel
theorem labelsOK321_4 : checkTagLabels models4 tags321_4 = true := by decide +kernel

def tags321_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (1246, [2, 1, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (1182, [1, 2, 0, 3, 6, 5]), (3298, [1, 2, 5, 7, 0, 3]), (94, [2, 1, 0, 3, 6, 7]), (1182, [1, 2, 0, 4, 6, 5]), (3298, [1, 2, 5, 7, 0, 4]), (94, [2, 1, 0, 4, 6, 7]), (1196, [2, 5, 1, 0, 7, 6]), (75, [1, 0, 3, 4, 5, 6]), (1101, [1, 5, 7, 0, 3, 4]), (11, [1, 0, 3, 4, 6, 7]), (77, [1, 5, 7, 0, 3, 6]), (77, [1, 5, 7, 0, 4, 6]), (75, [2, 0, 3, 4, 6, 5]), (1100, [2, 5, 7, 0, 3, 4]), (75, [2, 0, 3, 4, 6, 7]), (1100, [2, 5, 7, 0, 3, 6]), (1100, [2, 5, 7, 0, 4, 6]), (1, [5, 7, 0, 3, 4, 6]), (1182, [1, 2, 3, 4, 6, 5]), (3298, [1, 2, 5, 7, 3, 4]), (94, [2, 1, 3, 4, 6, 7]), (1196, [2, 5, 1, 3, 7, 6]), (1196, [2, 5, 1, 4, 7, 6]), (77, [1, 5, 7, 3, 4, 6]), (1100, [2, 5, 7, 3, 4, 6])]
theorem tagsOK321_6 : checkFootprintTags B321 6 tags321_6 = true := by decide +kernel
theorem labelsOK321_6 : checkTagLabels models6 tags321_6 = true := by decide +kernel


theorem score321_0 : Erdos23Certificate89H8.block0 B321 = (-8924626075477432320000000000000) := by decide +kernel


theorem score321_1 : fastTagged1 B321 tags321_4 + 0 = (-4707166428504037138920903328320) := by decide +kernel


theorem score321_2 : Erdos23Certificate89H8.independentPairScore B321 + (tg3 B321 tags321_6 + 0) = (0) := by decide +kernel


theorem score321_3 : fastTagged4 B321 tags321_4 + 0 = (2808692627955187270985355729600) := by decide +kernel


theorem score321_4 : taggedBlock4 B321 tags321_6 = (0) := by decide +kernel


theorem score321_5 : Erdos23Certificate89H8.block5 B321 = (2017228764674914560000000000000) := by decide +kernel


theorem score321_6 : taggedBlock6 B321 tags321_6 = (-12805593208539683867075974752000) := by decide +kernel


theorem score321_7 : taggedBlock7 B321 tags321_6 = (0) := by decide +kernel


theorem score321_8 : fastTagged15 B321 tags321_4 + 0 = (13280099724446004857825535680640) := by decide +kernel


theorem score321_9 : taggedBlock9 B321 tags321_6 = (0) := by decide +kernel


theorem score321_10 : fastTagged21 B321 tags321_4 + 0 = (1347734935187292275798188734720) := by decide +kernel


theorem score321_11 : taggedBlock11 B321 tags321_6 = (-29992294059485402041066631808000) := by decide +kernel


theorem score321_12 : taggedBlock12 B321 tags321_6 = (5692875692249119051345098816000) := by decide +kernel


theorem score321_13 : fastTagged29 B321 tags321_3 + 0 = (-11393063193323418691789724342400) := by decide +kernel


theorem score321_14 : fastTagged30 B321 tags321_4 + 0 = (4904857313263464086673191220480) := by decide +kernel


theorem score321_15 : fastTagged31 B321 tags321_4 + 0 = (-11443009120881483237333058540800) := by decide +kernel


theorem score321_16 : taggedBlock16 B321 tags321_6 = (36650982611689564979427114240000) := by decide +kernel


theorem score321_17 : fastTagged37 B321 tags321_3 + 0 = (-18746949121691677521206151888000) := by decide +kernel


theorem score321_18 : taggedBlock18 B321 tags321_6 = (576234382165374240000000000000) := by decide +kernel


theorem score321_19 : fastTagged43 B321 tags321_4 + 0 = (-12511729712109183000334250296320) := by decide +kernel


theorem score321_20 : taggedBlock20 B321 tags321_6 = (20813053510099065600000000000000) := by decide +kernel


theorem score321_21 : fastTagged48 B321 tags321_3 + 0 = (7400219593975365261685837132800) := by decide +kernel


theorem score321_22 : fastTagged49 B321 tags321_2 + 0 = (308214279761477491218358080000) := by decide +kernel


theorem score321_23 : taggedBlock23 B321 tags321_6 = (0) := by decide +kernel


theorem score321_24 : fastTagged51 B321 tags321_2 + 0 = (-45993438167816120323548729600) := by decide +kernel


theorem score321_25 : Erdos23Certificate89H8.block25 B321 = (14925587191568710272000000000000) := by decide +kernel


theorem score321_26 : taggedBlock26 B321 tags321_6 = (0) := by decide +kernel


theorem score321_27 : Erdos23Certificate89H8.compressedBlock27 B321 = (-266764035537236160000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked321 : score (Erdos23Enumeration.matrix 8 0x40209b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B321 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B321 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B321 x y = Erdos23Certificate89H8Core.B321 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B321 symmetric Erdos23Certificate89H8Core.tags321_2  Erdos23Certificate89H8Core.tags321_3  Erdos23Certificate89H8Core.tags321_4  Erdos23Certificate89H8Core.tags321_6
    Erdos23Certificate89H8Core.tagsOK321_2 Erdos23Certificate89H8Core.labelsOK321_2 Erdos23Certificate89H8Core.tagsOK321_3 Erdos23Certificate89H8Core.labelsOK321_3 Erdos23Certificate89H8Core.tagsOK321_4 Erdos23Certificate89H8Core.labelsOK321_4 Erdos23Certificate89H8Core.tagsOK321_6 Erdos23Certificate89H8Core.labelsOK321_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score321_0, Erdos23Certificate89H8Core.score321_1, Erdos23Certificate89H8Core.score321_2, Erdos23Certificate89H8Core.score321_3, Erdos23Certificate89H8Core.score321_4, Erdos23Certificate89H8Core.score321_5, Erdos23Certificate89H8Core.score321_6, Erdos23Certificate89H8Core.score321_7, Erdos23Certificate89H8Core.score321_8, Erdos23Certificate89H8Core.score321_9, Erdos23Certificate89H8Core.score321_10, Erdos23Certificate89H8Core.score321_11, Erdos23Certificate89H8Core.score321_12, Erdos23Certificate89H8Core.score321_13, Erdos23Certificate89H8Core.score321_14, Erdos23Certificate89H8Core.score321_15, Erdos23Certificate89H8Core.score321_16, Erdos23Certificate89H8Core.score321_17, Erdos23Certificate89H8Core.score321_18, Erdos23Certificate89H8Core.score321_19, Erdos23Certificate89H8Core.score321_20, Erdos23Certificate89H8Core.score321_21, Erdos23Certificate89H8Core.score321_22, Erdos23Certificate89H8Core.score321_23, Erdos23Certificate89H8Core.score321_24, Erdos23Certificate89H8Core.score321_25, Erdos23Certificate89H8Core.score321_26, Erdos23Certificate89H8Core.score321_27]
  decide +kernel

end Erdos23Certificate89H8
