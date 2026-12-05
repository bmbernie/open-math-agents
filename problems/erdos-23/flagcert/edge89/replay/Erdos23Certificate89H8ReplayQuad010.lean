import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B10 : Matrix 8 := fromRows 8 #[50, 1, 8, 4, 1, 1, 0, 0]

def tags10_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK10_2 : checkFootprintTags B10 2 tags10_2 = true := by decide +kernel
theorem labelsOK10_2 : checkTagLabels models2 tags10_2 = true := by decide +kernel

def tags10_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK10_3 : checkFootprintTags B10 3 tags10_3 = true := by decide +kernel
theorem labelsOK10_3 : checkTagLabels models3 tags10_3 = true := by decide +kernel

def tags10_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (3, [0, 4, 5, 2]), (1, [0, 4, 2, 6]), (1, [0, 4, 2, 7]), (1, [0, 5, 2, 6]), (1, [0, 5, 2, 7]), (0, [0, 2, 6, 7]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK10_4 : checkFootprintTags B10 4 tags10_4 = true := by decide +kernel
theorem labelsOK10_4 : checkTagLabels models4 tags10_4 = true := by decide +kernel

def tags10_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (76, [0, 2, 3, 1, 4, 6]), (76, [0, 2, 3, 1, 4, 7]), (76, [0, 2, 3, 1, 5, 6]), (76, [0, 2, 3, 1, 5, 7]), (12, [0, 2, 3, 1, 6, 7]), (11, [0, 1, 4, 5, 2, 6]), (11, [0, 1, 4, 5, 2, 7]), (3, [0, 1, 4, 2, 6, 7]), (3, [0, 1, 5, 2, 6, 7]), (11, [0, 1, 4, 5, 3, 6]), (11, [0, 1, 4, 5, 3, 7]), (3, [0, 1, 4, 3, 6, 7]), (3, [0, 1, 5, 3, 6, 7]), (11, [0, 1, 4, 5, 6, 7]), (76, [0, 2, 3, 4, 5, 6]), (76, [0, 2, 3, 4, 5, 7]), (12, [0, 2, 3, 4, 6, 7]), (12, [0, 2, 3, 5, 6, 7]), (3, [0, 4, 5, 2, 6, 7]), (3, [0, 4, 5, 3, 6, 7]), (1, [2, 3, 1, 4, 5, 6]), (1, [2, 3, 1, 4, 5, 7]), (1, [2, 3, 1, 4, 6, 7]), (1, [2, 3, 1, 5, 6, 7]), (0, [1, 2, 4, 5, 6, 7]), (0, [1, 3, 4, 5, 6, 7]), (1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK10_6 : checkFootprintTags B10 6 tags10_6 = true := by decide +kernel
theorem labelsOK10_6 : checkTagLabels models6 tags10_6 = true := by decide +kernel


theorem score10_0 : Erdos23Certificate89H8.block0 B10 = (55435658122677127680000000000000) := by decide +kernel


theorem score10_1 : fastTagged1 B10 tags10_4 + 0 = (41206762808425484597971780012800) := by decide +kernel


theorem score10_2 : Erdos23Certificate89H8.independentPairScore B10 + (tg3 B10 tags10_6 + 0) = (-72516343414269807360000000000000) := by decide +kernel


theorem score10_3 : fastTagged4 B10 tags10_4 + 0 = (-48765177719888888085021976320) := by decide +kernel


theorem score10_4 : taggedBlock4 B10 tags10_6 = (0) := by decide +kernel


theorem score10_5 : Erdos23Certificate89H8.block5 B10 = (161649085893039360000000000000) := by decide +kernel


theorem score10_6 : taggedBlock6 B10 tags10_6 = (-52190638718819173494643814400000) := by decide +kernel


theorem score10_7 : taggedBlock7 B10 tags10_6 = (0) := by decide +kernel


theorem score10_8 : fastTagged15 B10 tags10_4 + 0 = (0) := by decide +kernel


theorem score10_9 : taggedBlock9 B10 tags10_6 = (0) := by decide +kernel


theorem score10_10 : fastTagged21 B10 tags10_4 + 0 = (0) := by decide +kernel


theorem score10_11 : taggedBlock11 B10 tags10_6 = (-58083967892614688640000000000000) := by decide +kernel


theorem score10_12 : taggedBlock12 B10 tags10_6 = (0) := by decide +kernel


theorem score10_13 : fastTagged29 B10 tags10_3 + 0 = (0) := by decide +kernel


theorem score10_14 : fastTagged30 B10 tags10_4 + 0 = (82091297715138943021085132597760) := by decide +kernel


theorem score10_15 : fastTagged31 B10 tags10_4 + 0 = (14969713174171136415986049584640) := by decide +kernel


theorem score10_16 : taggedBlock16 B10 tags10_6 = (-22571040294849008569009011840000) := by decide +kernel


theorem score10_17 : fastTagged37 B10 tags10_3 + 0 = (30325272900276920180500725840000) := by decide +kernel


theorem score10_18 : taggedBlock18 B10 tags10_6 = (0) := by decide +kernel


theorem score10_19 : fastTagged43 B10 tags10_4 + 0 = (-9543523945016481200123640675840) := by decide +kernel


theorem score10_20 : taggedBlock20 B10 tags10_6 = (0) := by decide +kernel


theorem score10_21 : fastTagged48 B10 tags10_3 + 0 = (2866772571241082411709818755200) := by decide +kernel


theorem score10_22 : quadFast49 B10 tags10_2 + 0 = (-4370250987808706858313988224000) := by decide +kernel


theorem score10_23 : taggedBlock23 B10 tags10_6 = (0) := by decide +kernel


theorem score10_24 : fastTagged51 B10 tags10_2 + 0 = (2502419217449625313027133299200) := by decide +kernel


theorem score10_25 : Erdos23Certificate89H8.block25 B10 = (-40397303965306780800000000000000) := by decide +kernel


theorem score10_26 : taggedBlock26 B10 tags10_6 = (0) := by decide +kernel


theorem score10_27 : Erdos23Certificate89H8.compressedBlock27 B10 = (30015840449064919680000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked10 : score (Erdos23Enumeration.matrix 8 0x461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B10 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B10 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B10 x y = Erdos23Certificate89H8Core.B10 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B10 symmetric Erdos23Certificate89H8Core.tags10_2  Erdos23Certificate89H8Core.tags10_3  Erdos23Certificate89H8Core.tags10_4  Erdos23Certificate89H8Core.tags10_6
    Erdos23Certificate89H8Core.tagsOK10_2 Erdos23Certificate89H8Core.labelsOK10_2 Erdos23Certificate89H8Core.tagsOK10_3 Erdos23Certificate89H8Core.labelsOK10_3 Erdos23Certificate89H8Core.tagsOK10_4 Erdos23Certificate89H8Core.labelsOK10_4 Erdos23Certificate89H8Core.tagsOK10_6 Erdos23Certificate89H8Core.labelsOK10_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score10_0, Erdos23Certificate89H8Core.score10_1, Erdos23Certificate89H8Core.score10_2, Erdos23Certificate89H8Core.score10_3, Erdos23Certificate89H8Core.score10_4, Erdos23Certificate89H8Core.score10_5, Erdos23Certificate89H8Core.score10_6, Erdos23Certificate89H8Core.score10_7, Erdos23Certificate89H8Core.score10_8, Erdos23Certificate89H8Core.score10_9, Erdos23Certificate89H8Core.score10_10, Erdos23Certificate89H8Core.score10_11, Erdos23Certificate89H8Core.score10_12, Erdos23Certificate89H8Core.score10_13, Erdos23Certificate89H8Core.score10_14, Erdos23Certificate89H8Core.score10_15, Erdos23Certificate89H8Core.score10_16, Erdos23Certificate89H8Core.score10_17, Erdos23Certificate89H8Core.score10_18, Erdos23Certificate89H8Core.score10_19, Erdos23Certificate89H8Core.score10_20, Erdos23Certificate89H8Core.score10_21, Erdos23Certificate89H8Core.score10_22, Erdos23Certificate89H8Core.score10_23, Erdos23Certificate89H8Core.score10_24, Erdos23Certificate89H8Core.score10_25, Erdos23Certificate89H8Core.score10_26, Erdos23Certificate89H8Core.score10_27]
  decide +kernel

end Erdos23Certificate89H8

