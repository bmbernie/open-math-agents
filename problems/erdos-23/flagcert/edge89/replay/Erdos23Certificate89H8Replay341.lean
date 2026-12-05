import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B341 : Matrix 8 := fromRows 8 #[70, 57, 57, 70, 6, 6, 9, 0]

def tags341_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK341_2 : checkFootprintTags B341 2 tags341_2 = true := by decide +kernel
theorem labelsOK341_2 : checkTagLabels models2 tags341_2 = true := by decide +kernel

def tags341_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [3, 6, 4]), (0, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK341_3 : checkFootprintTags B341 3 tags341_3 = true := by decide +kernel
theorem labelsOK341_3 : checkTagLabels models3 tags341_3 = true := by decide +kernel

def tags341_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (0, [0, 3, 4, 7]), (3, [6, 0, 3, 5]), (0, [0, 3, 5, 7]), (3, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (3, [1, 3, 4, 7]), (13, [1, 3, 6, 5]), (3, [1, 3, 5, 7]), (3, [3, 1, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (3, [2, 3, 4, 7]), (13, [2, 3, 6, 5]), (3, [2, 3, 5, 7]), (3, [3, 2, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 6, 4, 5]), (0, [3, 4, 5, 7]), (1, [3, 6, 4, 7]), (1, [3, 6, 5, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK341_4 : checkFootprintTags B341 4 tags341_4 = true := by decide +kernel
theorem labelsOK341_4 : checkTagLabels models4 tags341_4 = true := by decide +kernel

def tags341_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (222, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 5, 1, 2, 6]), (222, [1, 2, 0, 3, 5, 7]), (222, [0, 3, 1, 2, 6, 7]), (3302, [1, 2, 0, 6, 4, 5]), (222, [1, 2, 0, 4, 5, 7]), (94, [0, 4, 1, 2, 6, 7]), (94, [0, 5, 1, 2, 6, 7]), (1118, [1, 6, 0, 3, 4, 5]), (75, [1, 0, 3, 4, 5, 7]), (94, [1, 6, 0, 3, 4, 7]), (94, [1, 6, 0, 3, 5, 7]), (77, [1, 0, 6, 4, 5, 7]), (1118, [2, 6, 0, 3, 4, 5]), (75, [2, 0, 3, 4, 5, 7]), (94, [2, 6, 0, 3, 4, 7]), (94, [2, 6, 0, 3, 5, 7]), (77, [2, 0, 6, 4, 5, 7]), (3, [6, 0, 3, 4, 5, 7]), (3302, [1, 2, 3, 6, 4, 5]), (222, [1, 2, 3, 4, 5, 7]), (94, [3, 4, 1, 2, 6, 7]), (94, [3, 5, 1, 2, 6, 7]), (30, [1, 2, 4, 5, 6, 7]), (77, [1, 3, 6, 4, 5, 7]), (77, [2, 3, 6, 4, 5, 7])]
theorem tagsOK341_6 : checkFootprintTags B341 6 tags341_6 = true := by decide +kernel
theorem labelsOK341_6 : checkTagLabels models6 tags341_6 = true := by decide +kernel


theorem score341_0 : Erdos23Certificate89H8.block0 B341 = (-21796682915108344320000000000000) := by decide +kernel


theorem score341_1 : fastTagged1 B341 tags341_4 + 0 = (0) := by decide +kernel


theorem score341_2 : Erdos23Certificate89H8.independentPairScore B341 + (tg3 B341 tags341_6 + 0) = (0) := by decide +kernel


theorem score341_3 : fastTagged4 B341 tags341_4 + 0 = (4027892554402657035900573531840) := by decide +kernel


theorem score341_4 : taggedBlock4 B341 tags341_6 = (-16183765262305703489539787136000) := by decide +kernel


theorem score341_5 : Erdos23Certificate89H8.block5 B341 = (-3944965527549446400000000000000) := by decide +kernel


theorem score341_6 : taggedBlock6 B341 tags341_6 = (-4085494219483036091668823040000) := by decide +kernel


theorem score341_7 : taggedBlock7 B341 tags341_6 = (0) := by decide +kernel


theorem score341_8 : fastTagged15 B341 tags341_4 + 0 = (4664748645065479268144023752960) := by decide +kernel


theorem score341_9 : taggedBlock9 B341 tags341_6 = (0) := by decide +kernel


theorem score341_10 : fastTagged21 B341 tags341_4 + 0 = (16836588084237272356407295703040) := by decide +kernel


theorem score341_11 : taggedBlock11 B341 tags341_6 = (0) := by decide +kernel


theorem score341_12 : taggedBlock12 B341 tags341_6 = (-15527703623270952960000000000000) := by decide +kernel


theorem score341_13 : fastTagged29 B341 tags341_3 + 0 = (-164884655093904382036542912000) := by decide +kernel


theorem score341_14 : fastTagged30 B341 tags341_4 + 0 = (-904594768505858370979883496960) := by decide +kernel


theorem score341_15 : fastTagged31 B341 tags341_4 + 0 = (4591078792419893145822656532480) := by decide +kernel


theorem score341_16 : taggedBlock16 B341 tags341_6 = (-854952858695184480000000000000) := by decide +kernel


theorem score341_17 : fastTagged37 B341 tags341_3 + 0 = (-32974826346686860929980690572800) := by decide +kernel


theorem score341_18 : taggedBlock18 B341 tags341_6 = (-1142959994572334400000000000000) := by decide +kernel


theorem score341_19 : fastTagged43 B341 tags341_4 + 0 = (7623321151292417712714576030720) := by decide +kernel


theorem score341_20 : taggedBlock20 B341 tags341_6 = (44491416307400240640000000000000) := by decide +kernel


theorem score341_21 : fastTagged48 B341 tags341_3 + 0 = (2723645001757606376783957500800) := by decide +kernel


theorem score341_22 : fastTagged49 B341 tags341_2 + 0 = (-1873638722430921620540786112000) := by decide +kernel


theorem score341_23 : taggedBlock23 B341 tags341_6 = (-2259917612583079680000000000000) := by decide +kernel


theorem score341_24 : fastTagged51 B341 tags341_2 + 0 = (-376527470472575901779642496000) := by decide +kernel


theorem score341_25 : Erdos23Certificate89H8.block25 B341 = (-13520461023379360512000000000000) := by decide +kernel


theorem score341_26 : taggedBlock26 B341 tags341_6 = (0) := by decide +kernel


theorem score341_27 : Erdos23Certificate89H8.compressedBlock27 B341 = (115826989649817600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked341 : score (Erdos23Enumeration.matrix 8 0x499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B341 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B341 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B341 x y = Erdos23Certificate89H8Core.B341 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B341 symmetric Erdos23Certificate89H8Core.tags341_2  Erdos23Certificate89H8Core.tags341_3  Erdos23Certificate89H8Core.tags341_4  Erdos23Certificate89H8Core.tags341_6
    Erdos23Certificate89H8Core.tagsOK341_2 Erdos23Certificate89H8Core.labelsOK341_2 Erdos23Certificate89H8Core.tagsOK341_3 Erdos23Certificate89H8Core.labelsOK341_3 Erdos23Certificate89H8Core.tagsOK341_4 Erdos23Certificate89H8Core.labelsOK341_4 Erdos23Certificate89H8Core.tagsOK341_6 Erdos23Certificate89H8Core.labelsOK341_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score341_0, Erdos23Certificate89H8Core.score341_1, Erdos23Certificate89H8Core.score341_2, Erdos23Certificate89H8Core.score341_3, Erdos23Certificate89H8Core.score341_4, Erdos23Certificate89H8Core.score341_5, Erdos23Certificate89H8Core.score341_6, Erdos23Certificate89H8Core.score341_7, Erdos23Certificate89H8Core.score341_8, Erdos23Certificate89H8Core.score341_9, Erdos23Certificate89H8Core.score341_10, Erdos23Certificate89H8Core.score341_11, Erdos23Certificate89H8Core.score341_12, Erdos23Certificate89H8Core.score341_13, Erdos23Certificate89H8Core.score341_14, Erdos23Certificate89H8Core.score341_15, Erdos23Certificate89H8Core.score341_16, Erdos23Certificate89H8Core.score341_17, Erdos23Certificate89H8Core.score341_18, Erdos23Certificate89H8Core.score341_19, Erdos23Certificate89H8Core.score341_20, Erdos23Certificate89H8Core.score341_21, Erdos23Certificate89H8Core.score341_22, Erdos23Certificate89H8Core.score341_23, Erdos23Certificate89H8Core.score341_24, Erdos23Certificate89H8Core.score341_25, Erdos23Certificate89H8Core.score341_26, Erdos23Certificate89H8Core.score341_27]
  decide +kernel

end Erdos23Certificate89H8
