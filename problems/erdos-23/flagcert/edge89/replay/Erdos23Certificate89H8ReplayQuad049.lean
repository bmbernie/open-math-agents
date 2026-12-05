import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B49 : Matrix 8 := fromRows 8 #[30, 33, 1, 1, 1, 66, 32, 0]

def tags49_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK49_2 : checkFootprintTags B49 2 tags49_2 = true := by decide +kernel
theorem labelsOK49_2 : checkTagLabels models2 tags49_2 = true := by decide +kernel

def tags49_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [5, 6, 0]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (3, [5, 1, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK49_3 : checkFootprintTags B49 3 tags49_3 = true := by decide +kernel
theorem labelsOK49_3 : checkTagLabels models3 tags49_3 = true := by decide +kernel

def tags49_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (13, [1, 5, 6, 0]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (3, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (12, [0, 5, 6, 2]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (12, [0, 5, 6, 3]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (12, [0, 5, 6, 4]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [5, 6, 0, 7]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (1, [1, 5, 2, 4]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (3, [5, 1, 6, 2]), (1, [1, 5, 2, 7]), (0, [1, 2, 6, 7]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (3, [5, 1, 6, 3]), (1, [1, 5, 3, 7]), (0, [1, 3, 6, 7]), (3, [5, 1, 6, 4]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (3, [5, 1, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (1, [5, 6, 2, 4]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (1, [5, 6, 2, 7]), (1, [5, 6, 3, 4]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK49_4 : checkFootprintTags B49 4 tags49_4 = true := by decide +kernel
theorem labelsOK49_4 : checkTagLabels models4 tags49_4 = true := by decide +kernel

def tags49_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (75, [0, 1, 2, 3, 4, 6]), (75, [0, 1, 2, 3, 4, 7]), (1110, [0, 5, 1, 6, 2, 3]), (77, [0, 1, 5, 2, 3, 7]), (11, [0, 1, 2, 3, 6, 7]), (1110, [0, 5, 1, 6, 2, 4]), (77, [0, 1, 5, 2, 4, 7]), (11, [0, 1, 2, 4, 6, 7]), (86, [0, 5, 1, 6, 2, 7]), (1110, [0, 5, 1, 6, 3, 4]), (77, [0, 1, 5, 3, 4, 7]), (11, [0, 1, 3, 4, 6, 7]), (86, [0, 5, 1, 6, 3, 7]), (86, [0, 5, 1, 6, 4, 7]), (1100, [0, 5, 6, 2, 3, 4]), (11, [0, 2, 3, 4, 5, 7]), (11, [0, 2, 3, 4, 6, 7]), (76, [0, 5, 6, 2, 3, 7]), (76, [0, 5, 6, 2, 4, 7]), (76, [0, 5, 6, 3, 4, 7]), (3, [5, 1, 6, 2, 3, 4]), (1, [1, 5, 2, 3, 4, 7]), (0, [1, 2, 3, 4, 6, 7]), (3, [5, 1, 6, 2, 3, 7]), (3, [5, 1, 6, 2, 4, 7]), (3, [5, 1, 6, 3, 4, 7]), (1, [5, 6, 2, 3, 4, 7])]
theorem tagsOK49_6 : checkFootprintTags B49 6 tags49_6 = true := by decide +kernel
theorem labelsOK49_6 : checkTagLabels models6 tags49_6 = true := by decide +kernel


theorem score49_0 : Erdos23Certificate89H8.block0 B49 = (29691544443415303680000000000000) := by decide +kernel


theorem score49_1 : fastTagged1 B49 tags49_4 + 0 = (-14544341106061166557419747925440) := by decide +kernel


theorem score49_2 : Erdos23Certificate89H8.independentPairScore B49 + (tg3 B49 tags49_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score49_3 : fastTagged4 B49 tags49_4 + 0 = (3958752162598660835504440787520) := by decide +kernel


theorem score49_4 : taggedBlock4 B49 tags49_6 = (0) := by decide +kernel


theorem score49_5 : Erdos23Certificate89H8.block5 B49 = (732175271397884160000000000000) := by decide +kernel


theorem score49_6 : taggedBlock6 B49 tags49_6 = (-21264103764472726080000000000000) := by decide +kernel


theorem score49_7 : taggedBlock7 B49 tags49_6 = (0) := by decide +kernel


theorem score49_8 : fastTagged15 B49 tags49_4 + 0 = (0) := by decide +kernel


theorem score49_9 : taggedBlock9 B49 tags49_6 = (-1426315463762112000000000000000) := by decide +kernel


theorem score49_10 : fastTagged21 B49 tags49_4 + 0 = (5519696454228676711397299407360) := by decide +kernel


theorem score49_11 : taggedBlock11 B49 tags49_6 = (-6587523078744263040000000000000) := by decide +kernel


theorem score49_12 : taggedBlock12 B49 tags49_6 = (0) := by decide +kernel


theorem score49_13 : fastTagged29 B49 tags49_3 + 0 = (986934292271838617647840099200) := by decide +kernel


theorem score49_14 : fastTagged30 B49 tags49_4 + 0 = (38150800083658601542442077977600) := by decide +kernel


theorem score49_15 : fastTagged31 B49 tags49_4 + 0 = (1454694716038510939818376615680) := by decide +kernel


theorem score49_16 : taggedBlock16 B49 tags49_6 = (-14104191446562996977965683840000) := by decide +kernel


theorem score49_17 : fastTagged37 B49 tags49_3 + 0 = (7115202549718299235578635625600) := by decide +kernel


theorem score49_18 : taggedBlock18 B49 tags49_6 = (178913079134974800000000000000) := by decide +kernel


theorem score49_19 : fastTagged43 B49 tags49_4 + 0 = (37035449374518511200670081893120) := by decide +kernel


theorem score49_20 : taggedBlock20 B49 tags49_6 = (-20472997599016522560000000000000) := by decide +kernel


theorem score49_21 : fastTagged48 B49 tags49_3 + 0 = (-2241821799826839450254211408000) := by decide +kernel


theorem score49_22 : quadFast49 B49 tags49_2 + 0 = (2020755059559523901348713440000) := by decide +kernel


theorem score49_23 : taggedBlock23 B49 tags49_6 = (0) := by decide +kernel


theorem score49_24 : fastTagged51 B49 tags49_2 + 0 = (-345790987324553839229206214400) := by decide +kernel


theorem score49_25 : Erdos23Certificate89H8.block25 B49 = (13684739694983368704000000000000) := by decide +kernel


theorem score49_26 : taggedBlock26 B49 tags49_6 = (0) := by decide +kernel


theorem score49_27 : Erdos23Certificate89H8.compressedBlock27 B49 = (-2543850260184119040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked49 : score (Erdos23Enumeration.matrix 8 0x10084b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B49 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B49 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B49 x y = Erdos23Certificate89H8Core.B49 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B49 symmetric Erdos23Certificate89H8Core.tags49_2  Erdos23Certificate89H8Core.tags49_3  Erdos23Certificate89H8Core.tags49_4  Erdos23Certificate89H8Core.tags49_6
    Erdos23Certificate89H8Core.tagsOK49_2 Erdos23Certificate89H8Core.labelsOK49_2 Erdos23Certificate89H8Core.tagsOK49_3 Erdos23Certificate89H8Core.labelsOK49_3 Erdos23Certificate89H8Core.tagsOK49_4 Erdos23Certificate89H8Core.labelsOK49_4 Erdos23Certificate89H8Core.tagsOK49_6 Erdos23Certificate89H8Core.labelsOK49_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score49_0, Erdos23Certificate89H8Core.score49_1, Erdos23Certificate89H8Core.score49_2, Erdos23Certificate89H8Core.score49_3, Erdos23Certificate89H8Core.score49_4, Erdos23Certificate89H8Core.score49_5, Erdos23Certificate89H8Core.score49_6, Erdos23Certificate89H8Core.score49_7, Erdos23Certificate89H8Core.score49_8, Erdos23Certificate89H8Core.score49_9, Erdos23Certificate89H8Core.score49_10, Erdos23Certificate89H8Core.score49_11, Erdos23Certificate89H8Core.score49_12, Erdos23Certificate89H8Core.score49_13, Erdos23Certificate89H8Core.score49_14, Erdos23Certificate89H8Core.score49_15, Erdos23Certificate89H8Core.score49_16, Erdos23Certificate89H8Core.score49_17, Erdos23Certificate89H8Core.score49_18, Erdos23Certificate89H8Core.score49_19, Erdos23Certificate89H8Core.score49_20, Erdos23Certificate89H8Core.score49_21, Erdos23Certificate89H8Core.score49_22, Erdos23Certificate89H8Core.score49_23, Erdos23Certificate89H8Core.score49_24, Erdos23Certificate89H8Core.score49_25, Erdos23Certificate89H8Core.score49_26, Erdos23Certificate89H8Core.score49_27]
  decide +kernel

end Erdos23Certificate89H8

