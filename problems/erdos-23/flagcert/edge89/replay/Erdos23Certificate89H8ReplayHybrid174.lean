import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B174 : Matrix 8 := fromRows 8 #[70, 41, 177, 210, 12, 6, 9, 12]

def tags174_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK174_2 : checkFootprintTags B174 2 tags174_2 = true := by decide +kernel
theorem labelsOK174_2 : checkTagLabels models2 tags174_2 = true := by decide +kernel

def tags174_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (3, [6, 0, 3]), (1, [3, 7, 0]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (1, [2, 7, 1]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (3, [3, 1, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [3, 6, 2]), (3, [7, 2, 3]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [2, 4, 7]), (1, [2, 5, 6]), (3, [2, 5, 7]), (1, [2, 7, 6]), (1, [3, 4, 5]), (3, [3, 4, 6]), (3, [3, 4, 7]), (1, [3, 6, 5]), (1, [3, 7, 5]), (3, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK174_3 : checkFootprintTags B174 3 tags174_3 = true := by decide +kernel
theorem labelsOK174_3 : checkTagLabels models3 tags174_3 = true := by decide +kernel

def tags174_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (13, [0, 2, 7, 1]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (13, [1, 3, 7, 0]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [0, 6, 3, 2]), (13, [2, 7, 3, 0]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (11, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (11, [2, 0, 5, 7]), (13, [0, 2, 7, 6]), (1, [3, 4, 0, 5]), (13, [3, 6, 0, 4]), (3, [3, 4, 7, 0]), (3, [6, 0, 3, 5]), (1, [3, 7, 0, 5]), (13, [3, 6, 0, 7]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (3, [3, 1, 6, 2]), (13, [3, 7, 2, 1]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (3, [2, 4, 7, 1]), (3, [5, 1, 2, 6]), (13, [2, 5, 1, 7]), (1, [2, 7, 1, 6]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (11, [3, 1, 4, 7]), (13, [1, 3, 6, 5]), (13, [1, 3, 7, 5]), (11, [3, 1, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (13, [3, 4, 2, 6]), (30, [2, 3, 4, 7]), (12, [2, 3, 6, 5]), (13, [2, 7, 3, 5]), (13, [3, 7, 2, 6]), (3, [2, 4, 5, 6]), (11, [2, 4, 5, 7]), (3, [2, 4, 7, 6]), (3, [2, 5, 7, 6]), (3, [3, 4, 6, 5]), (3, [3, 4, 7, 5]), (11, [3, 4, 6, 7]), (3, [3, 6, 7, 5]), (0, [4, 5, 6, 7])]
theorem tagsOK174_4 : checkFootprintTags B174 4 tags174_4 = true := by decide +kernel
theorem labelsOK174_4 : checkTagLabels models4 tags174_4 = true := by decide +kernel

def tags174_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [0, 3, 4, 2, 1, 6]), (3308, [2, 3, 1, 0, 4, 7]), (3448, [0, 3, 5, 1, 2, 6]), (3308, [1, 2, 7, 3, 0, 5]), (3308, [0, 3, 7, 2, 1, 6]), (1197, [0, 2, 5, 1, 4, 6]), (1118, [2, 1, 0, 5, 4, 7]), (1109, [0, 2, 4, 7, 1, 6]), (1197, [0, 2, 5, 1, 7, 6]), (1197, [1, 3, 6, 0, 4, 5]), (1109, [1, 3, 4, 7, 0, 5]), (1118, [3, 0, 1, 6, 4, 7]), (1197, [1, 3, 6, 0, 7, 5]), (13, [0, 1, 5, 6, 4, 7]), (1260, [2, 3, 6, 0, 4, 5]), (1118, [2, 3, 4, 7, 0, 5]), (3308, [2, 3, 6, 0, 4, 7]), (1260, [2, 3, 6, 0, 7, 5]), (1101, [2, 0, 6, 4, 5, 7]), (77, [3, 6, 0, 4, 7, 5]), (1260, [3, 2, 5, 1, 4, 6]), (3308, [2, 3, 1, 5, 4, 7]), (1118, [3, 2, 4, 7, 1, 6]), (1260, [3, 2, 5, 1, 7, 6]), (77, [2, 5, 1, 4, 7, 6]), (1101, [3, 1, 5, 4, 6, 7]), (1182, [2, 3, 4, 7, 6, 5])]
theorem tagsOK174_6 : checkFootprintTags B174 6 tags174_6 = true := by decide +kernel
theorem labelsOK174_6 : checkTagLabels models6 tags174_6 = true := by decide +kernel


theorem score174_0 : Erdos23Certificate89H8.block0 B174 = (-34668739754739256320000000000000) := by decide +kernel


theorem score174_1 : fastTagged1 B174 tags174_4 + 0 = (-651083751670777686325888306560) := by decide +kernel


theorem score174_2 : Erdos23Certificate89H8.independentPairScore B174 + (tg3 B174 tags174_6 + 0) = (0) := by decide +kernel


theorem score174_3 : fastTagged4 B174 tags174_4 + 0 = (1197876947855402689680498295680) := by decide +kernel


theorem score174_4 : taggedBlock4 B174 tags174_6 = (0) := by decide +kernel


theorem score174_5 : Erdos23Certificate89H8.block5 B174 = (-180666625409867520000000000000) := by decide +kernel


theorem score174_6 : taggedBlock6 B174 tags174_6 = (-51072834990744040320000000000000) := by decide +kernel


theorem score174_7 : taggedBlock7 B174 tags174_6 = (0) := by decide +kernel


theorem score174_8 : fastTagged15 B174 tags174_4 + 0 = (19555079550571249674065222952960) := by decide +kernel


theorem score174_9 : taggedBlock9 B174 tags174_6 = (72690993688443641280000000000000) := by decide +kernel


theorem score174_10 : fastTagged21 B174 tags174_4 + 0 = (-9598183438641960969877516427520) := by decide +kernel


theorem score174_11 : taggedBlock11 B174 tags174_6 = (0) := by decide +kernel


theorem score174_12 : taggedBlock12 B174 tags174_6 = (0) := by decide +kernel


theorem score174_13 : memoGram29 B174 tags174_3 + 0 = (-5924093282355772722921701932800) := by decide +kernel


theorem score174_14 : fastTagged30 B174 tags174_4 + 0 = (-5311388883947860990425190567680) := by decide +kernel


theorem score174_15 : fastTagged31 B174 tags174_4 + 0 = (7781946211750291402836870831360) := by decide +kernel


theorem score174_16 : taggedBlock16 B174 tags174_6 = (4176873856657434240000000000000) := by decide +kernel


theorem score174_17 : memoGram37 B174 tags174_3 + 0 = (-3636375925349278645846849152000) := by decide +kernel


theorem score174_18 : taggedBlock18 B174 tags174_6 = (-8370065231789184000000000000000) := by decide +kernel


theorem score174_19 : fastTagged43 B174 tags174_4 + 0 = (295962952805146670094825016320) := by decide +kernel


theorem score174_20 : taggedBlock20 B174 tags174_6 = (12388107415815331200000000000000) := by decide +kernel


theorem score174_21 : memoGram48 B174 tags174_3 + 0 = (6795690007233392634806791200000) := by decide +kernel


theorem score174_22 : quadFast49 B174 tags174_2 + 0 = (159699244456067635473073920000) := by decide +kernel


theorem score174_23 : taggedBlock23 B174 tags174_6 = (-3827279827761667200000000000000) := by decide +kernel


theorem score174_24 : memoGram51 B174 tags174_2 + 0 = (4655903832009515915769139200) := by decide +kernel


theorem score174_25 : Erdos23Certificate89H8.block25 B174 = (-4966763056107519744000000000000) := by decide +kernel


theorem score174_26 : taggedBlock26 B174 tags174_6 = (0) := by decide +kernel


theorem score174_27 : Erdos23Certificate89H8.compressedBlock27 B174 = (3034980174743193600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked174 : score (Erdos23Enumeration.matrix 8 0x1849b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B174 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B174 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B174 x y = Erdos23Certificate89H8Core.B174 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B174 symmetric Erdos23Certificate89H8Core.tags174_2  Erdos23Certificate89H8Core.tags174_3  Erdos23Certificate89H8Core.tags174_4  Erdos23Certificate89H8Core.tags174_6
    Erdos23Certificate89H8Core.tagsOK174_2 Erdos23Certificate89H8Core.labelsOK174_2 Erdos23Certificate89H8Core.tagsOK174_3 Erdos23Certificate89H8Core.labelsOK174_3 Erdos23Certificate89H8Core.tagsOK174_4 Erdos23Certificate89H8Core.labelsOK174_4 Erdos23Certificate89H8Core.tagsOK174_6 Erdos23Certificate89H8Core.labelsOK174_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score174_0, Erdos23Certificate89H8Core.score174_1, Erdos23Certificate89H8Core.score174_2, Erdos23Certificate89H8Core.score174_3, Erdos23Certificate89H8Core.score174_4, Erdos23Certificate89H8Core.score174_5, Erdos23Certificate89H8Core.score174_6, Erdos23Certificate89H8Core.score174_7, Erdos23Certificate89H8Core.score174_8, Erdos23Certificate89H8Core.score174_9, Erdos23Certificate89H8Core.score174_10, Erdos23Certificate89H8Core.score174_11, Erdos23Certificate89H8Core.score174_12, Erdos23Certificate89H8Core.score174_13, Erdos23Certificate89H8Core.score174_14, Erdos23Certificate89H8Core.score174_15, Erdos23Certificate89H8Core.score174_16, Erdos23Certificate89H8Core.score174_17, Erdos23Certificate89H8Core.score174_18, Erdos23Certificate89H8Core.score174_19, Erdos23Certificate89H8Core.score174_20, Erdos23Certificate89H8Core.score174_21, Erdos23Certificate89H8Core.score174_22, Erdos23Certificate89H8Core.score174_23, Erdos23Certificate89H8Core.score174_24, Erdos23Certificate89H8Core.score174_25, Erdos23Certificate89H8Core.score174_26, Erdos23Certificate89H8Core.score174_27]
  decide +kernel

end Erdos23Certificate89H8

