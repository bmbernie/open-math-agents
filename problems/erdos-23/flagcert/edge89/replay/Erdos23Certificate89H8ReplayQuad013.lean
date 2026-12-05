import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B13 : Matrix 8 := fromRows 8 #[114, 129, 8, 4, 1, 1, 1, 2]

def tags13_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK13_2 : checkFootprintTags B13 2 tags13_2 = true := by decide +kernel
theorem labelsOK13_2 : checkTagLabels models2 tags13_2 = true := by decide +kernel

def tags13_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (1, [0, 6, 2]), (0, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (3, [0, 4, 5]), (3, [0, 4, 6]), (1, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (1, [1, 7, 3]), (0, [1, 4, 5]), (0, [1, 4, 6]), (1, [1, 7, 4]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK13_3 : checkFootprintTags B13 3 tags13_3 = true := by decide +kernel
theorem labelsOK13_3 : checkTagLabels models3 tags13_3 = true := by decide +kernel

def tags13_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (3, [0, 1, 6, 2]), (3, [1, 0, 7, 2]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (3, [0, 1, 6, 3]), (3, [1, 0, 7, 3]), (11, [0, 1, 4, 5]), (11, [0, 1, 4, 6]), (13, [0, 1, 7, 4]), (11, [0, 1, 5, 6]), (13, [0, 1, 7, 5]), (13, [0, 1, 7, 6]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (12, [0, 2, 3, 6]), (1, [2, 3, 0, 7]), (3, [0, 4, 5, 2]), (3, [0, 4, 6, 2]), (1, [0, 4, 2, 7]), (3, [0, 5, 6, 2]), (1, [0, 5, 2, 7]), (1, [0, 6, 2, 7]), (3, [0, 4, 5, 3]), (3, [0, 4, 6, 3]), (1, [0, 4, 3, 7]), (3, [0, 5, 6, 3]), (1, [0, 5, 3, 7]), (1, [0, 6, 3, 7]), (11, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (3, [0, 4, 6, 7]), (3, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (12, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (1, [1, 7, 2, 4]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (1, [1, 7, 2, 6]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (1, [1, 7, 3, 4]), (0, [1, 3, 5, 6]), (1, [1, 7, 3, 5]), (1, [1, 7, 3, 6]), (0, [1, 4, 5, 6]), (1, [1, 7, 4, 5]), (1, [1, 7, 4, 6]), (1, [1, 7, 5, 6]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK13_4 : checkFootprintTags B13 4 tags13_4 = true := by decide +kernel
theorem labelsOK13_4 : checkTagLabels models4 tags13_4 = true := by decide +kernel

def tags13_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1100, [0, 2, 3, 1, 4, 6]), (1185, [0, 1, 2, 3, 7, 4]), (1100, [0, 2, 3, 1, 5, 6]), (1185, [0, 1, 2, 3, 7, 5]), (1185, [0, 1, 2, 3, 7, 6]), (75, [0, 1, 4, 5, 6, 2]), (77, [0, 1, 7, 4, 5, 2]), (77, [0, 1, 7, 4, 6, 2]), (77, [0, 1, 7, 5, 6, 2]), (75, [0, 1, 4, 5, 6, 3]), (77, [0, 1, 7, 4, 5, 3]), (77, [0, 1, 7, 4, 6, 3]), (77, [0, 1, 7, 5, 6, 3]), (1101, [0, 1, 7, 4, 5, 6]), (1100, [0, 2, 3, 4, 5, 6]), (76, [0, 2, 3, 4, 5, 7]), (76, [0, 2, 3, 4, 6, 7]), (76, [0, 2, 3, 5, 6, 7]), (11, [0, 4, 5, 6, 2, 7]), (11, [0, 4, 5, 6, 3, 7]), (1, [2, 3, 1, 4, 5, 6]), (12, [1, 2, 3, 7, 4, 5]), (12, [1, 2, 3, 7, 4, 6]), (12, [1, 2, 3, 7, 5, 6]), (1, [1, 7, 2, 4, 5, 6]), (1, [1, 7, 3, 4, 5, 6]), (1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK13_6 : checkFootprintTags B13 6 tags13_6 = true := by decide +kernel
theorem labelsOK13_6 : checkTagLabels models6 tags13_6 = true := by decide +kernel


theorem score13_0 : Erdos23Certificate89H8.block0 B13 = (29691544443415303680000000000000) := by decide +kernel


theorem score13_1 : fastTagged1 B13 tags13_4 + 0 = (211837120569425369753780411520) := by decide +kernel


theorem score13_2 : Erdos23Certificate89H8.independentPairScore B13 + (tg3 B13 tags13_6 + 0) = (0) := by decide +kernel


theorem score13_3 : fastTagged4 B13 tags13_4 + 0 = (-14090871125508318438475929347520) := by decide +kernel


theorem score13_4 : taggedBlock4 B13 tags13_6 = (0) := by decide +kernel


theorem score13_5 : Erdos23Certificate89H8.block5 B13 = (-1217122529077002240000000000000) := by decide +kernel


theorem score13_6 : taggedBlock6 B13 tags13_6 = (-1921741508566258099400056608000) := by decide +kernel


theorem score13_7 : taggedBlock7 B13 tags13_6 = (0) := by decide +kernel


theorem score13_8 : fastTagged15 B13 tags13_4 + 0 = (0) := by decide +kernel


theorem score13_9 : taggedBlock9 B13 tags13_6 = (0) := by decide +kernel


theorem score13_10 : fastTagged21 B13 tags13_4 + 0 = (31612009357446795528212888720640) := by decide +kernel


theorem score13_11 : taggedBlock11 B13 tags13_6 = (-52018047792007133760000000000000) := by decide +kernel


theorem score13_12 : taggedBlock12 B13 tags13_6 = (0) := by decide +kernel


theorem score13_13 : fastTagged29 B13 tags13_3 + 0 = (4161767390659952421008737507200) := by decide +kernel


theorem score13_14 : fastTagged30 B13 tags13_4 + 0 = (15491298793059305407366533388800) := by decide +kernel


theorem score13_15 : fastTagged31 B13 tags13_4 + 0 = (-710672524929031509792989395200) := by decide +kernel


theorem score13_16 : taggedBlock16 B13 tags13_6 = (-21285137633296116286693324800000) := by decide +kernel


theorem score13_17 : fastTagged37 B13 tags13_3 + 0 = (-13387763772328732143939979689600) := by decide +kernel


theorem score13_18 : taggedBlock18 B13 tags13_6 = (2862374481721117440000000000000) := by decide +kernel


theorem score13_19 : fastTagged43 B13 tags13_4 + 0 = (16611914723111288025762392570880) := by decide +kernel


theorem score13_20 : taggedBlock20 B13 tags13_6 = (-16801878770898439680000000000000) := by decide +kernel


theorem score13_21 : fastTagged48 B13 tags13_3 + 0 = (-5290069144934786544160094851200) := by decide +kernel


theorem score13_22 : quadFast49 B13 tags13_2 + 0 = (-3912152726620920511883305152000) := by decide +kernel


theorem score13_23 : taggedBlock23 B13 tags13_6 = (0) := by decide +kernel


theorem score13_24 : fastTagged51 B13 tags13_2 + 0 = (458656480560997342411075411200) := by decide +kernel


theorem score13_25 : Erdos23Certificate89H8.block25 B13 = (20107444097915121024000000000000) := by decide +kernel


theorem score13_26 : taggedBlock26 B13 tags13_6 = (0) := by decide +kernel


theorem score13_27 : Erdos23Certificate89H8.compressedBlock27 B13 = (9304526862306910080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked13 : score (Erdos23Enumeration.matrix 8 0x408461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B13 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B13 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B13 x y = Erdos23Certificate89H8Core.B13 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B13 symmetric Erdos23Certificate89H8Core.tags13_2  Erdos23Certificate89H8Core.tags13_3  Erdos23Certificate89H8Core.tags13_4  Erdos23Certificate89H8Core.tags13_6
    Erdos23Certificate89H8Core.tagsOK13_2 Erdos23Certificate89H8Core.labelsOK13_2 Erdos23Certificate89H8Core.tagsOK13_3 Erdos23Certificate89H8Core.labelsOK13_3 Erdos23Certificate89H8Core.tagsOK13_4 Erdos23Certificate89H8Core.labelsOK13_4 Erdos23Certificate89H8Core.tagsOK13_6 Erdos23Certificate89H8Core.labelsOK13_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score13_0, Erdos23Certificate89H8Core.score13_1, Erdos23Certificate89H8Core.score13_2, Erdos23Certificate89H8Core.score13_3, Erdos23Certificate89H8Core.score13_4, Erdos23Certificate89H8Core.score13_5, Erdos23Certificate89H8Core.score13_6, Erdos23Certificate89H8Core.score13_7, Erdos23Certificate89H8Core.score13_8, Erdos23Certificate89H8Core.score13_9, Erdos23Certificate89H8Core.score13_10, Erdos23Certificate89H8Core.score13_11, Erdos23Certificate89H8Core.score13_12, Erdos23Certificate89H8Core.score13_13, Erdos23Certificate89H8Core.score13_14, Erdos23Certificate89H8Core.score13_15, Erdos23Certificate89H8Core.score13_16, Erdos23Certificate89H8Core.score13_17, Erdos23Certificate89H8Core.score13_18, Erdos23Certificate89H8Core.score13_19, Erdos23Certificate89H8Core.score13_20, Erdos23Certificate89H8Core.score13_21, Erdos23Certificate89H8Core.score13_22, Erdos23Certificate89H8Core.score13_23, Erdos23Certificate89H8Core.score13_24, Erdos23Certificate89H8Core.score13_25, Erdos23Certificate89H8Core.score13_26, Erdos23Certificate89H8Core.score13_27]
  decide +kernel

end Erdos23Certificate89H8

