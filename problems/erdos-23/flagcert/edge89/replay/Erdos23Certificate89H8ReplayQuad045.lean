import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B45 : Matrix 8 := fromRows 8 #[30, 97, 1, 1, 1, 130, 2, 32]

def tags45_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK45_2 : checkFootprintTags B45 2 tags45_2 = true := by decide +kernel
theorem labelsOK45_2 : checkTagLabels models2 tags45_2 = true := by decide +kernel

def tags45_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [1, 6, 2]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (1, [1, 6, 3]), (0, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (3, [5, 1, 7]), (1, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK45_3 : checkFootprintTags B45 3 tags45_3 = true := by decide +kernel
theorem labelsOK45_3 : checkTagLabels models3 tags45_3 = true := by decide +kernel

def tags45_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (13, [0, 1, 6, 3]), (3, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (13, [1, 5, 7, 0]), (3, [1, 0, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (3, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (12, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (12, [0, 5, 7, 3]), (1, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (12, [0, 5, 7, 4]), (1, [0, 4, 6, 7]), (1, [5, 7, 0, 6]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (1, [1, 6, 2, 3]), (0, [1, 2, 3, 7]), (1, [1, 5, 2, 4]), (1, [1, 6, 2, 4]), (0, [1, 2, 4, 7]), (3, [1, 5, 6, 2]), (3, [5, 1, 7, 2]), (1, [1, 6, 2, 7]), (1, [1, 5, 3, 4]), (1, [1, 6, 3, 4]), (0, [1, 3, 4, 7]), (3, [1, 5, 6, 3]), (3, [5, 1, 7, 3]), (1, [1, 6, 3, 7]), (3, [1, 5, 6, 4]), (3, [5, 1, 7, 4]), (1, [1, 6, 4, 7]), (13, [1, 5, 7, 6]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (1, [5, 7, 2, 3]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (1, [5, 7, 2, 4]), (0, [2, 4, 6, 7]), (1, [5, 7, 2, 6]), (0, [3, 4, 5, 6]), (1, [5, 7, 3, 4]), (0, [3, 4, 6, 7]), (1, [5, 7, 3, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK45_4 : checkFootprintTags B45 4 tags45_4 = true := by decide +kernel
theorem labelsOK45_4 : checkTagLabels models4 tags45_4 = true := by decide +kernel

def tags45_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 1, 6, 2, 3, 4]), (75, [0, 1, 2, 3, 4, 7]), (1109, [0, 1, 5, 6, 2, 3]), (1110, [0, 5, 1, 7, 2, 3]), (77, [0, 1, 6, 2, 3, 7]), (1109, [0, 1, 5, 6, 2, 4]), (1110, [0, 5, 1, 7, 2, 4]), (77, [0, 1, 6, 2, 4, 7]), (1187, [1, 0, 5, 7, 2, 6]), (1109, [0, 1, 5, 6, 3, 4]), (1110, [0, 5, 1, 7, 3, 4]), (77, [0, 1, 6, 3, 4, 7]), (1187, [1, 0, 5, 7, 3, 6]), (1187, [1, 0, 5, 7, 4, 6]), (11, [0, 2, 3, 4, 5, 6]), (1100, [0, 5, 7, 2, 3, 4]), (11, [0, 2, 3, 4, 6, 7]), (76, [0, 5, 7, 2, 3, 6]), (76, [0, 5, 7, 2, 4, 6]), (76, [0, 5, 7, 3, 4, 6]), (3, [1, 5, 6, 2, 3, 4]), (3, [5, 1, 7, 2, 3, 4]), (1, [1, 6, 2, 3, 4, 7]), (13, [1, 5, 7, 6, 2, 3]), (13, [1, 5, 7, 6, 2, 4]), (13, [1, 5, 7, 6, 3, 4]), (1, [5, 7, 2, 3, 4, 6])]
theorem tagsOK45_6 : checkFootprintTags B45 6 tags45_6 = true := by decide +kernel
theorem labelsOK45_6 : checkTagLabels models6 tags45_6 = true := by decide +kernel


theorem score45_0 : Erdos23Certificate89H8.block0 B45 = (16819487603784391680000000000000) := by decide +kernel


theorem score45_1 : fastTagged1 B45 tags45_4 + 0 = (-17447247368074495911861518224320) := by decide +kernel


theorem score45_2 : Erdos23Certificate89H8.independentPairScore B45 + (tg3 B45 tags45_6 + 0) = (0) := by decide +kernel


theorem score45_3 : fastTagged4 B45 tags45_4 + 0 = (-2664250413812269325342404680960) := by decide +kernel


theorem score45_4 : taggedBlock4 B45 tags45_6 = (0) := by decide +kernel


theorem score45_5 : Erdos23Certificate89H8.block5 B45 = (-66561388308898560000000000000) := by decide +kernel


theorem score45_6 : taggedBlock6 B45 tags45_6 = (-11856291314604770880000000000000) := by decide +kernel


theorem score45_7 : taggedBlock7 B45 tags45_6 = (0) := by decide +kernel


theorem score45_8 : fastTagged15 B45 tags45_4 + 0 = (0) := by decide +kernel


theorem score45_9 : taggedBlock9 B45 tags45_6 = (-56492085377642412960000000000000) := by decide +kernel


theorem score45_10 : fastTagged21 B45 tags45_4 + 0 = (2558881834954291265500543714560) := by decide +kernel


theorem score45_11 : taggedBlock11 B45 tags45_6 = (124072834348281329280000000000000) := by decide +kernel


theorem score45_12 : taggedBlock12 B45 tags45_6 = (0) := by decide +kernel


theorem score45_13 : fastTagged29 B45 tags45_3 + 0 = (872950068138535560067160851200) := by decide +kernel


theorem score45_14 : fastTagged30 B45 tags45_4 + 0 = (134971913810584133620627530240) := by decide +kernel


theorem score45_15 : fastTagged31 B45 tags45_4 + 0 = (-2668376272638942122277324648960) := by decide +kernel


theorem score45_16 : taggedBlock16 B45 tags45_6 = (-13732821160998269297965683840000) := by decide +kernel


theorem score45_17 : fastTagged37 B45 tags45_3 + 0 = (-12820590041234299752165705475200) := by decide +kernel


theorem score45_18 : taggedBlock18 B45 tags45_6 = (-17673640727986005840000000000000) := by decide +kernel


theorem score45_19 : fastTagged43 B45 tags45_4 + 0 = (-717005402159971787189887633920) := by decide +kernel


theorem score45_20 : taggedBlock20 B45 tags45_6 = (-7379715122228433600000000000000) := by decide +kernel


theorem score45_21 : fastTagged48 B45 tags45_3 + 0 = (-7905290802011628040826233315200) := by decide +kernel


theorem score45_22 : quadFast49 B45 tags45_2 + 0 = (-2526090091072627279486166496000) := by decide +kernel


theorem score45_23 : taggedBlock23 B45 tags45_6 = (0) := by decide +kernel


theorem score45_24 : fastTagged51 B45 tags45_2 + 0 = (1610602480192099623688964736000) := by decide +kernel


theorem score45_25 : Erdos23Certificate89H8.block25 B45 = (10124374556106961920000000000000) := by decide +kernel


theorem score45_26 : taggedBlock26 B45 tags45_6 = (0) := by decide +kernel


theorem score45_27 : Erdos23Certificate89H8.compressedBlock27 B45 = (-2390017539555455040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked45 : score (Erdos23Enumeration.matrix 8 0x401084b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B45 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B45 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B45 x y = Erdos23Certificate89H8Core.B45 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B45 symmetric Erdos23Certificate89H8Core.tags45_2  Erdos23Certificate89H8Core.tags45_3  Erdos23Certificate89H8Core.tags45_4  Erdos23Certificate89H8Core.tags45_6
    Erdos23Certificate89H8Core.tagsOK45_2 Erdos23Certificate89H8Core.labelsOK45_2 Erdos23Certificate89H8Core.tagsOK45_3 Erdos23Certificate89H8Core.labelsOK45_3 Erdos23Certificate89H8Core.tagsOK45_4 Erdos23Certificate89H8Core.labelsOK45_4 Erdos23Certificate89H8Core.tagsOK45_6 Erdos23Certificate89H8Core.labelsOK45_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score45_0, Erdos23Certificate89H8Core.score45_1, Erdos23Certificate89H8Core.score45_2, Erdos23Certificate89H8Core.score45_3, Erdos23Certificate89H8Core.score45_4, Erdos23Certificate89H8Core.score45_5, Erdos23Certificate89H8Core.score45_6, Erdos23Certificate89H8Core.score45_7, Erdos23Certificate89H8Core.score45_8, Erdos23Certificate89H8Core.score45_9, Erdos23Certificate89H8Core.score45_10, Erdos23Certificate89H8Core.score45_11, Erdos23Certificate89H8Core.score45_12, Erdos23Certificate89H8Core.score45_13, Erdos23Certificate89H8Core.score45_14, Erdos23Certificate89H8Core.score45_15, Erdos23Certificate89H8Core.score45_16, Erdos23Certificate89H8Core.score45_17, Erdos23Certificate89H8Core.score45_18, Erdos23Certificate89H8Core.score45_19, Erdos23Certificate89H8Core.score45_20, Erdos23Certificate89H8Core.score45_21, Erdos23Certificate89H8Core.score45_22, Erdos23Certificate89H8Core.score45_23, Erdos23Certificate89H8Core.score45_24, Erdos23Certificate89H8Core.score45_25, Erdos23Certificate89H8Core.score45_26, Erdos23Certificate89H8Core.score45_27]
  decide +kernel

end Erdos23Certificate89H8

