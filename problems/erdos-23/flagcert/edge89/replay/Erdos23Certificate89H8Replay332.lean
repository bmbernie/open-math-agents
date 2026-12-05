import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B332 : Matrix 8 := fromRows 8 #[6, 121, 57, 6, 6, 6, 2, 0]

def tags332_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK332_2 : checkFootprintTags B332 2 tags332_2 = true := by decide +kernel
theorem labelsOK332_2 : checkTagLabels models2 tags332_2 = true := by decide +kernel

def tags332_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK332_3 : checkFootprintTags B332 3 tags332_3 = true := by decide +kernel
theorem labelsOK332_3 : checkTagLabels models3 tags332_3 = true := by decide +kernel

def tags332_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (13, [1, 3, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (13, [1, 4, 2, 6]), (3, [4, 1, 2, 7]), (13, [1, 5, 2, 6]), (3, [5, 1, 2, 7]), (1, [1, 6, 2, 7]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (3, [1, 4, 6, 7]), (3, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK332_4 : checkFootprintTags B332 4 tags332_4 = true := by decide +kernel
theorem labelsOK332_4 : checkTagLabels models4 tags332_4 = true := by decide +kernel

def tags332_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (1246, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (1246, [1, 2, 0, 3, 5, 6]), (222, [1, 2, 0, 3, 5, 7]), (94, [1, 2, 0, 3, 6, 7]), (1246, [1, 2, 0, 4, 5, 6]), (222, [1, 2, 0, 4, 5, 7]), (94, [1, 2, 0, 4, 6, 7]), (94, [1, 2, 0, 5, 6, 7]), (1099, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (75, [1, 0, 3, 4, 6, 7]), (75, [1, 0, 3, 5, 6, 7]), (75, [1, 0, 4, 5, 6, 7]), (75, [2, 0, 3, 4, 5, 6]), (75, [2, 0, 3, 4, 5, 7]), (11, [2, 0, 3, 4, 6, 7]), (11, [2, 0, 3, 5, 6, 7]), (11, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (1246, [1, 2, 3, 4, 5, 6]), (222, [1, 2, 3, 4, 5, 7]), (94, [1, 2, 3, 4, 6, 7]), (94, [1, 2, 3, 5, 6, 7]), (94, [1, 2, 4, 5, 6, 7]), (75, [1, 3, 4, 5, 6, 7]), (11, [2, 3, 4, 5, 6, 7])]
theorem tagsOK332_6 : checkFootprintTags B332 6 tags332_6 = true := by decide +kernel
theorem labelsOK332_6 : checkTagLabels models6 tags332_6 = true := by decide +kernel


theorem score332_0 : Erdos23Certificate89H8.block0 B332 = (-8924626075477432320000000000000) := by decide +kernel


theorem score332_1 : fastTagged1 B332 tags332_4 + 0 = (0) := by decide +kernel


theorem score332_2 : Erdos23Certificate89H8.independentPairScore B332 + (tg3 B332 tags332_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score332_3 : fastTagged4 B332 tags332_4 + 0 = (10913738323993071901290523607040) := by decide +kernel


theorem score332_4 : taggedBlock4 B332 tags332_6 = (0) := by decide +kernel


theorem score332_5 : Erdos23Certificate89H8.block5 B332 = (-3013340875663345920000000000000) := by decide +kernel


theorem score332_6 : taggedBlock6 B332 tags332_6 = (-29218919620998540580571039616000) := by decide +kernel


theorem score332_7 : taggedBlock7 B332 tags332_6 = (0) := by decide +kernel


theorem score332_8 : fastTagged15 B332 tags332_4 + 0 = (31123847590927554264439819104000) := by decide +kernel


theorem score332_9 : taggedBlock9 B332 tags332_6 = (0) := by decide +kernel


theorem score332_10 : fastTagged21 B332 tags332_4 + 0 = (-5600999479978328927497990963200) := by decide +kernel


theorem score332_11 : taggedBlock11 B332 tags332_6 = (-3227581675775761920000000000000) := by decide +kernel


theorem score332_12 : taggedBlock12 B332 tags332_6 = (0) := by decide +kernel


theorem score332_13 : fastTagged29 B332 tags332_3 + 0 = (1131917876012619570975195110400) := by decide +kernel


theorem score332_14 : fastTagged30 B332 tags332_4 + 0 = (19715384346386375688807373977600) := by decide +kernel


theorem score332_15 : fastTagged31 B332 tags332_4 + 0 = (11606361801678966038390441349120) := by decide +kernel


theorem score332_16 : taggedBlock16 B332 tags332_6 = (0) := by decide +kernel


theorem score332_17 : fastTagged37 B332 tags332_3 + 0 = (59520008450229237306570046118400) := by decide +kernel


theorem score332_18 : taggedBlock18 B332 tags332_6 = (9655304596080010560000000000000) := by decide +kernel


theorem score332_19 : fastTagged43 B332 tags332_4 + 0 = (-2948192676782487069925825059840) := by decide +kernel


theorem score332_20 : taggedBlock20 B332 tags332_6 = (-37314114719195825280000000000000) := by decide +kernel


theorem score332_21 : fastTagged48 B332 tags332_3 + 0 = (4158667694178018125845565932800) := by decide +kernel


theorem score332_22 : fastTagged49 B332 tags332_2 + 0 = (12619364051000505910860701568000) := by decide +kernel


theorem score332_23 : taggedBlock23 B332 tags332_6 = (0) := by decide +kernel


theorem score332_24 : fastTagged51 B332 tags332_2 + 0 = (-1018394300512893579894968025600) := by decide +kernel


theorem score332_25 : Erdos23Certificate89H8.block25 B332 = (14916677122128418560000000000000) := by decide +kernel


theorem score332_26 : taggedBlock26 B332 tags332_6 = (2897122578616062720000000000000) := by decide +kernel


theorem score332_27 : Erdos23Certificate89H8.compressedBlock27 B332 = (-29963718303722501760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked332 : score (Erdos23Enumeration.matrix 8 0x119b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B332 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B332 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B332 x y = Erdos23Certificate89H8Core.B332 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B332 symmetric Erdos23Certificate89H8Core.tags332_2  Erdos23Certificate89H8Core.tags332_3  Erdos23Certificate89H8Core.tags332_4  Erdos23Certificate89H8Core.tags332_6
    Erdos23Certificate89H8Core.tagsOK332_2 Erdos23Certificate89H8Core.labelsOK332_2 Erdos23Certificate89H8Core.tagsOK332_3 Erdos23Certificate89H8Core.labelsOK332_3 Erdos23Certificate89H8Core.tagsOK332_4 Erdos23Certificate89H8Core.labelsOK332_4 Erdos23Certificate89H8Core.tagsOK332_6 Erdos23Certificate89H8Core.labelsOK332_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score332_0, Erdos23Certificate89H8Core.score332_1, Erdos23Certificate89H8Core.score332_2, Erdos23Certificate89H8Core.score332_3, Erdos23Certificate89H8Core.score332_4, Erdos23Certificate89H8Core.score332_5, Erdos23Certificate89H8Core.score332_6, Erdos23Certificate89H8Core.score332_7, Erdos23Certificate89H8Core.score332_8, Erdos23Certificate89H8Core.score332_9, Erdos23Certificate89H8Core.score332_10, Erdos23Certificate89H8Core.score332_11, Erdos23Certificate89H8Core.score332_12, Erdos23Certificate89H8Core.score332_13, Erdos23Certificate89H8Core.score332_14, Erdos23Certificate89H8Core.score332_15, Erdos23Certificate89H8Core.score332_16, Erdos23Certificate89H8Core.score332_17, Erdos23Certificate89H8Core.score332_18, Erdos23Certificate89H8Core.score332_19, Erdos23Certificate89H8Core.score332_20, Erdos23Certificate89H8Core.score332_21, Erdos23Certificate89H8Core.score332_22, Erdos23Certificate89H8Core.score332_23, Erdos23Certificate89H8Core.score332_24, Erdos23Certificate89H8Core.score332_25, Erdos23Certificate89H8Core.score332_26, Erdos23Certificate89H8Core.score332_27]
  decide +kernel

end Erdos23Certificate89H8
