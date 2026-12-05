import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B41 : Matrix 8 := fromRows 8 #[30, 33, 1, 1, 1, 2, 0, 0]

def tags41_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK41_2 : checkFootprintTags B41 2 tags41_2 = true := by decide +kernel
theorem labelsOK41_2 : checkTagLabels models2 tags41_2 = true := by decide +kernel

def tags41_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK41_3 : checkFootprintTags B41 3 tags41_3 = true := by decide +kernel
theorem labelsOK41_3 : checkTagLabels models3 tags41_3 = true := by decide +kernel

def tags41_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (3, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (1, [1, 5, 2, 4]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (1, [1, 5, 2, 6]), (1, [1, 5, 2, 7]), (0, [1, 2, 6, 7]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (1, [1, 5, 3, 6]), (1, [1, 5, 3, 7]), (0, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK41_4 : checkFootprintTags B41 4 tags41_4 = true := by decide +kernel
theorem labelsOK41_4 : checkTagLabels models4 tags41_4 = true := by decide +kernel

def tags41_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (75, [0, 1, 2, 3, 4, 6]), (75, [0, 1, 2, 3, 4, 7]), (77, [0, 1, 5, 2, 3, 6]), (77, [0, 1, 5, 2, 3, 7]), (11, [0, 1, 2, 3, 6, 7]), (77, [0, 1, 5, 2, 4, 6]), (77, [0, 1, 5, 2, 4, 7]), (11, [0, 1, 2, 4, 6, 7]), (13, [0, 1, 5, 2, 6, 7]), (77, [0, 1, 5, 3, 4, 6]), (77, [0, 1, 5, 3, 4, 7]), (11, [0, 1, 3, 4, 6, 7]), (13, [0, 1, 5, 3, 6, 7]), (13, [0, 1, 5, 4, 6, 7]), (11, [0, 2, 3, 4, 5, 6]), (11, [0, 2, 3, 4, 5, 7]), (11, [0, 2, 3, 4, 6, 7]), (3, [0, 2, 3, 5, 6, 7]), (3, [0, 2, 4, 5, 6, 7]), (3, [0, 3, 4, 5, 6, 7]), (1, [1, 5, 2, 3, 4, 6]), (1, [1, 5, 2, 3, 4, 7]), (0, [1, 2, 3, 4, 6, 7]), (1, [1, 5, 2, 3, 6, 7]), (1, [1, 5, 2, 4, 6, 7]), (1, [1, 5, 3, 4, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK41_6 : checkFootprintTags B41 6 tags41_6 = true := by decide +kernel
theorem labelsOK41_6 : checkTagLabels models6 tags41_6 = true := by decide +kernel


theorem score41_0 : Erdos23Certificate89H8.block0 B41 = (42563601283046215680000000000000) := by decide +kernel


theorem score41_1 : fastTagged1 B41 tags41_4 + 0 = (0) := by decide +kernel


theorem score41_2 : Erdos23Certificate89H8.independentPairScore B41 + (tg3 B41 tags41_6 + 0) = (-72516343414269807360000000000000) := by decide +kernel


theorem score41_3 : fastTagged4 B41 tags41_4 + 0 = (6329448666533609928947741434560) := by decide +kernel


theorem score41_4 : taggedBlock4 B41 tags41_6 = (0) := by decide +kernel


theorem score41_5 : Erdos23Certificate89H8.block5 B41 = (-1668789092601671040000000000000) := by decide +kernel


theorem score41_6 : taggedBlock6 B41 tags41_6 = (-20289513560344902720000000000000) := by decide +kernel


theorem score41_7 : taggedBlock7 B41 tags41_6 = (0) := by decide +kernel


theorem score41_8 : fastTagged15 B41 tags41_4 + 0 = (0) := by decide +kernel


theorem score41_9 : taggedBlock9 B41 tags41_6 = (-6564220723225186560000000000000) := by decide +kernel


theorem score41_10 : fastTagged21 B41 tags41_4 + 0 = (38025496836877074106881029955840) := by decide +kernel


theorem score41_11 : taggedBlock11 B41 tags41_6 = (-64323070864655581440000000000000) := by decide +kernel


theorem score41_12 : taggedBlock12 B41 tags41_6 = (0) := by decide +kernel


theorem score41_13 : fastTagged29 B41 tags41_3 + 0 = (4161767390659952421008737507200) := by decide +kernel


theorem score41_14 : fastTagged30 B41 tags41_4 + 0 = (26987417275986406342050060960000) := by decide +kernel


theorem score41_15 : fastTagged31 B41 tags41_4 + 0 = (-1483372951514670117367022135040) := by decide +kernel


theorem score41_16 : taggedBlock16 B41 tags41_6 = (0) := by decide +kernel


theorem score41_17 : fastTagged37 B41 tags41_3 + 0 = (38547915289808929095525366240000) := by decide +kernel


theorem score41_18 : taggedBlock18 B41 tags41_6 = (4534098379803780480000000000000) := by decide +kernel


theorem score41_19 : fastTagged43 B41 tags41_4 + 0 = (34218448674961069247175464371200) := by decide +kernel


theorem score41_20 : taggedBlock20 B41 tags41_6 = (-42489996361582936320000000000000) := by decide +kernel


theorem score41_21 : fastTagged48 B41 tags41_3 + 0 = (2933247462903407665286072524800) := by decide +kernel


theorem score41_22 : quadFast49 B41 tags41_2 + 0 = (-1790150772020516966467471680000) := by decide +kernel


theorem score41_23 : taggedBlock23 B41 tags41_6 = (0) := by decide +kernel


theorem score41_24 : fastTagged51 B41 tags41_2 + 0 = (458656480560997342411075411200) := by decide +kernel


theorem score41_25 : Erdos23Certificate89H8.block25 B41 = (16759875834854482176000000000000) := by decide +kernel


theorem score41_26 : taggedBlock26 B41 tags41_6 = (0) := by decide +kernel


theorem score41_27 : Erdos23Certificate89H8.compressedBlock27 B41 = (-4527387457937245440000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked41 : score (Erdos23Enumeration.matrix 8 0x84b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B41 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B41 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B41 x y = Erdos23Certificate89H8Core.B41 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B41 symmetric Erdos23Certificate89H8Core.tags41_2  Erdos23Certificate89H8Core.tags41_3  Erdos23Certificate89H8Core.tags41_4  Erdos23Certificate89H8Core.tags41_6
    Erdos23Certificate89H8Core.tagsOK41_2 Erdos23Certificate89H8Core.labelsOK41_2 Erdos23Certificate89H8Core.tagsOK41_3 Erdos23Certificate89H8Core.labelsOK41_3 Erdos23Certificate89H8Core.tagsOK41_4 Erdos23Certificate89H8Core.labelsOK41_4 Erdos23Certificate89H8Core.tagsOK41_6 Erdos23Certificate89H8Core.labelsOK41_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score41_0, Erdos23Certificate89H8Core.score41_1, Erdos23Certificate89H8Core.score41_2, Erdos23Certificate89H8Core.score41_3, Erdos23Certificate89H8Core.score41_4, Erdos23Certificate89H8Core.score41_5, Erdos23Certificate89H8Core.score41_6, Erdos23Certificate89H8Core.score41_7, Erdos23Certificate89H8Core.score41_8, Erdos23Certificate89H8Core.score41_9, Erdos23Certificate89H8Core.score41_10, Erdos23Certificate89H8Core.score41_11, Erdos23Certificate89H8Core.score41_12, Erdos23Certificate89H8Core.score41_13, Erdos23Certificate89H8Core.score41_14, Erdos23Certificate89H8Core.score41_15, Erdos23Certificate89H8Core.score41_16, Erdos23Certificate89H8Core.score41_17, Erdos23Certificate89H8Core.score41_18, Erdos23Certificate89H8Core.score41_19, Erdos23Certificate89H8Core.score41_20, Erdos23Certificate89H8Core.score41_21, Erdos23Certificate89H8Core.score41_22, Erdos23Certificate89H8Core.score41_23, Erdos23Certificate89H8Core.score41_24, Erdos23Certificate89H8Core.score41_25, Erdos23Certificate89H8Core.score41_26, Erdos23Certificate89H8Core.score41_27]
  decide +kernel

end Erdos23Certificate89H8

