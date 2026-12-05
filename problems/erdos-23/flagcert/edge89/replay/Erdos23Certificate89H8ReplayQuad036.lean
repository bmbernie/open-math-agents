import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B36 : Matrix 8 := fromRows 8 #[126, 129, 1, 1, 1, 1, 1, 2]

def tags36_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK36_2 : checkFootprintTags B36 2 tags36_2 = true := by decide +kernel
theorem labelsOK36_2 : checkTagLabels models2 tags36_2 = true := by decide +kernel

def tags36_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (3, [0, 3, 5]), (3, [0, 3, 6]), (1, [0, 3, 7]), (3, [0, 4, 5]), (3, [0, 4, 6]), (1, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (1, [1, 7, 3]), (0, [1, 4, 5]), (0, [1, 4, 6]), (1, [1, 7, 4]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK36_3 : checkFootprintTags B36 3 tags36_3 = true := by decide +kernel
theorem labelsOK36_3 : checkTagLabels models3 tags36_3 = true := by decide +kernel

def tags36_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [0, 1, 3, 4]), (11, [0, 1, 3, 5]), (11, [0, 1, 3, 6]), (13, [0, 1, 7, 3]), (11, [0, 1, 4, 5]), (11, [0, 1, 4, 6]), (13, [0, 1, 7, 4]), (11, [0, 1, 5, 6]), (13, [0, 1, 7, 5]), (13, [0, 1, 7, 6]), (11, [0, 2, 3, 4]), (11, [0, 2, 3, 5]), (11, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (11, [0, 2, 4, 5]), (11, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (11, [0, 3, 4, 5]), (11, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (11, [0, 3, 5, 6]), (3, [0, 3, 5, 7]), (3, [0, 3, 6, 7]), (11, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (3, [0, 4, 6, 7]), (3, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (1, [1, 7, 2, 3]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (1, [1, 7, 2, 4]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (1, [1, 7, 2, 6]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (1, [1, 7, 3, 4]), (0, [1, 3, 5, 6]), (1, [1, 7, 3, 5]), (1, [1, 7, 3, 6]), (0, [1, 4, 5, 6]), (1, [1, 7, 4, 5]), (1, [1, 7, 4, 6]), (1, [1, 7, 5, 6]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK36_4 : checkFootprintTags B36 4 tags36_4 = true := by decide +kernel
theorem labelsOK36_4 : checkTagLabels models4 tags36_4 = true := by decide +kernel

def tags36_6 : List (RootTag 8) := [(1099, [0, 1, 2, 3, 4, 5]), (1099, [0, 1, 2, 3, 4, 6]), (1101, [0, 1, 7, 2, 3, 4]), (1099, [0, 1, 2, 3, 5, 6]), (1101, [0, 1, 7, 2, 3, 5]), (1101, [0, 1, 7, 2, 3, 6]), (1099, [0, 1, 2, 4, 5, 6]), (1101, [0, 1, 7, 2, 4, 5]), (1101, [0, 1, 7, 2, 4, 6]), (1101, [0, 1, 7, 2, 5, 6]), (1099, [0, 1, 3, 4, 5, 6]), (1101, [0, 1, 7, 3, 4, 5]), (1101, [0, 1, 7, 3, 4, 6]), (1101, [0, 1, 7, 3, 5, 6]), (1101, [0, 1, 7, 4, 5, 6]), (1099, [0, 2, 3, 4, 5, 6]), (75, [0, 2, 3, 4, 5, 7]), (75, [0, 2, 3, 4, 6, 7]), (75, [0, 2, 3, 5, 6, 7]), (75, [0, 2, 4, 5, 6, 7]), (75, [0, 3, 4, 5, 6, 7]), (0, [1, 2, 3, 4, 5, 6]), (1, [1, 7, 2, 3, 4, 5]), (1, [1, 7, 2, 3, 4, 6]), (1, [1, 7, 2, 3, 5, 6]), (1, [1, 7, 2, 4, 5, 6]), (1, [1, 7, 3, 4, 5, 6]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK36_6 : checkFootprintTags B36 6 tags36_6 = true := by decide +kernel
theorem labelsOK36_6 : checkTagLabels models6 tags36_6 = true := by decide +kernel


theorem score36_0 : Erdos23Certificate89H8.block0 B36 = (16819487603784391680000000000000) := by decide +kernel


theorem score36_1 : fastTagged1 B36 tags36_4 + 0 = (0) := by decide +kernel


theorem score36_2 : Erdos23Certificate89H8.independentPairScore B36 + (tg3 B36 tags36_6 + 0) = (-72516343414269807360000000000000) := by decide +kernel


theorem score36_3 : fastTagged4 B36 tags36_4 + 0 = (-6444463641982550094459116937600) := by decide +kernel


theorem score36_4 : taggedBlock4 B36 tags36_6 = (0) := by decide +kernel


theorem score36_5 : Erdos23Certificate89H8.block5 B36 = (-1854210102890745600000000000000) := by decide +kernel


theorem score36_6 : taggedBlock6 B36 tags36_6 = (0) := by decide +kernel


theorem score36_7 : taggedBlock7 B36 tags36_6 = (0) := by decide +kernel


theorem score36_8 : fastTagged15 B36 tags36_4 + 0 = (0) := by decide +kernel


theorem score36_9 : taggedBlock9 B36 tags36_6 = (0) := by decide +kernel


theorem score36_10 : fastTagged21 B36 tags36_4 + 0 = (45417686491187961081095720448000) := by decide +kernel


theorem score36_11 : taggedBlock11 B36 tags36_6 = (18547530419047291200000000000000) := by decide +kernel


theorem score36_12 : taggedBlock12 B36 tags36_6 = (0) := by decide +kernel


theorem score36_13 : fastTagged29 B36 tags36_3 + 0 = (20482194931993527741372028896000) := by decide +kernel


theorem score36_14 : fastTagged30 B36 tags36_4 + 0 = (6868867117235694476852669184000) := by decide +kernel


theorem score36_15 : fastTagged31 B36 tags36_4 + 0 = (-40924002767702149508377487846400) := by decide +kernel


theorem score36_16 : taggedBlock16 B36 tags36_6 = (0) := by decide +kernel


theorem score36_17 : fastTagged37 B36 tags36_3 + 0 = (37280937880018989802276247232000) := by decide +kernel


theorem score36_18 : taggedBlock18 B36 tags36_6 = (2976626459096136000000000000000) := by decide +kernel


theorem score36_19 : fastTagged43 B36 tags36_4 + 0 = (-24190901151869562053185896192000) := by decide +kernel


theorem score36_20 : taggedBlock20 B36 tags36_6 = (-43243184840224723200000000000000) := by decide +kernel


theorem score36_21 : fastTagged48 B36 tags36_3 + 0 = (4561307255351615717551680000000) := by decide +kernel


theorem score36_22 : quadFast49 B36 tags36_2 + 0 = (9457410882578179276330122240000) := by decide +kernel


theorem score36_23 : taggedBlock23 B36 tags36_6 = (0) := by decide +kernel


theorem score36_24 : fastTagged51 B36 tags36_2 + 0 = (5418614426644669910598138816000) := by decide +kernel


theorem score36_25 : Erdos23Certificate89H8.block25 B36 = (46275778039843376640000000000000) := by decide +kernel


theorem score36_26 : taggedBlock26 B36 tags36_6 = (14391141504647181120000000000000) := by decide +kernel


theorem score36_27 : Erdos23Certificate89H8.compressedBlock27 B36 = (-39449586796699907520000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked36 : score (Erdos23Enumeration.matrix 8 0x40844b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B36 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B36 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B36 x y = Erdos23Certificate89H8Core.B36 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B36 symmetric Erdos23Certificate89H8Core.tags36_2  Erdos23Certificate89H8Core.tags36_3  Erdos23Certificate89H8Core.tags36_4  Erdos23Certificate89H8Core.tags36_6
    Erdos23Certificate89H8Core.tagsOK36_2 Erdos23Certificate89H8Core.labelsOK36_2 Erdos23Certificate89H8Core.tagsOK36_3 Erdos23Certificate89H8Core.labelsOK36_3 Erdos23Certificate89H8Core.tagsOK36_4 Erdos23Certificate89H8Core.labelsOK36_4 Erdos23Certificate89H8Core.tagsOK36_6 Erdos23Certificate89H8Core.labelsOK36_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score36_0, Erdos23Certificate89H8Core.score36_1, Erdos23Certificate89H8Core.score36_2, Erdos23Certificate89H8Core.score36_3, Erdos23Certificate89H8Core.score36_4, Erdos23Certificate89H8Core.score36_5, Erdos23Certificate89H8Core.score36_6, Erdos23Certificate89H8Core.score36_7, Erdos23Certificate89H8Core.score36_8, Erdos23Certificate89H8Core.score36_9, Erdos23Certificate89H8Core.score36_10, Erdos23Certificate89H8Core.score36_11, Erdos23Certificate89H8Core.score36_12, Erdos23Certificate89H8Core.score36_13, Erdos23Certificate89H8Core.score36_14, Erdos23Certificate89H8Core.score36_15, Erdos23Certificate89H8Core.score36_16, Erdos23Certificate89H8Core.score36_17, Erdos23Certificate89H8Core.score36_18, Erdos23Certificate89H8Core.score36_19, Erdos23Certificate89H8Core.score36_20, Erdos23Certificate89H8Core.score36_21, Erdos23Certificate89H8Core.score36_22, Erdos23Certificate89H8Core.score36_23, Erdos23Certificate89H8Core.score36_24, Erdos23Certificate89H8Core.score36_25, Erdos23Certificate89H8Core.score36_26, Erdos23Certificate89H8Core.score36_27]
  decide +kernel

end Erdos23Certificate89H8

