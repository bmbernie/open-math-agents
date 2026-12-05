import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B382 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 38, 25, 0, 0]

def tags382_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK382_2 : checkFootprintTags B382 2 tags382_2 = true := by decide +kernel
theorem labelsOK382_2 : checkTagLabels models2 tags382_2 = true := by decide +kernel

def tags382_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [5, 0, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK382_3 : checkFootprintTags B382 3 tags382_3 = true := by decide +kernel
theorem labelsOK382_3 : checkTagLabels models3 tags382_3 = true := by decide +kernel

def tags382_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 4, 6]), (3, [5, 0, 4, 7]), (0, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (30, [1, 5, 3, 4]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (3, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (30, [2, 5, 3, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK382_4 : checkFootprintTags B382 4 tags382_4 = true := by decide +kernel
theorem labelsOK382_4 : checkTagLabels models4 tags382_4 = true := by decide +kernel

def tags382_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (222, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (30, [0, 3, 1, 2, 6, 7]), (222, [0, 4, 1, 2, 5, 6]), (222, [0, 4, 1, 2, 5, 7]), (30, [0, 4, 1, 2, 6, 7]), (11, [0, 1, 2, 5, 6, 7]), (222, [1, 5, 0, 3, 4, 6]), (222, [1, 5, 0, 3, 4, 7]), (11, [1, 0, 3, 4, 6, 7]), (30, [0, 3, 1, 5, 6, 7]), (30, [0, 4, 1, 5, 6, 7]), (222, [2, 5, 0, 3, 4, 6]), (222, [2, 5, 0, 3, 4, 7]), (11, [2, 0, 3, 4, 6, 7]), (30, [0, 3, 2, 5, 6, 7]), (30, [0, 4, 2, 5, 6, 7]), (11, [5, 0, 3, 4, 6, 7]), (222, [3, 4, 1, 2, 5, 6]), (222, [3, 4, 1, 2, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (11, [4, 1, 2, 5, 6, 7]), (30, [1, 5, 3, 4, 6, 7]), (30, [2, 5, 3, 4, 6, 7])]
theorem tagsOK382_6 : checkFootprintTags B382 6 tags382_6 = true := by decide +kernel
theorem labelsOK382_6 : checkTagLabels models6 tags382_6 = true := by decide +kernel


theorem score382_0 : Erdos23Certificate89H8.block0 B382 = (-8924626075477432320000000000000) := by decide +kernel


theorem score382_1 : fastTagged1 B382 tags382_4 + 0 = (0) := by decide +kernel


theorem score382_2 : Erdos23Certificate89H8.independentPairScore B382 + (tg3 B382 tags382_6 + 0) = (0) := by decide +kernel


theorem score382_3 : fastTagged4 B382 tags382_4 + 0 = (-8945723906346602794952244096000) := by decide +kernel


theorem score382_4 : taggedBlock4 B382 tags382_6 = (0) := by decide +kernel


theorem score382_5 : Erdos23Certificate89H8.block5 B382 = (-4733958633059335680000000000000) := by decide +kernel


theorem score382_6 : taggedBlock6 B382 tags382_6 = (-46140016957250545289526128640000) := by decide +kernel


theorem score382_7 : taggedBlock7 B382 tags382_6 = (0) := by decide +kernel


theorem score382_8 : fastTagged15 B382 tags382_4 + 0 = (-51314215730146549170856296963840) := by decide +kernel


theorem score382_9 : taggedBlock9 B382 tags382_6 = (0) := by decide +kernel


theorem score382_10 : fastTagged21 B382 tags382_4 + 0 = (0) := by decide +kernel


theorem score382_11 : taggedBlock11 B382 tags382_6 = (1201274579479645440000000000000) := by decide +kernel


theorem score382_12 : taggedBlock12 B382 tags382_6 = (0) := by decide +kernel


theorem score382_13 : fastTagged29 B382 tags382_3 + 0 = (0) := by decide +kernel


theorem score382_14 : fastTagged30 B382 tags382_4 + 0 = (60863853842890896101478209925120) := by decide +kernel


theorem score382_15 : fastTagged31 B382 tags382_4 + 0 = (77466520960471598054339079544320) := by decide +kernel


theorem score382_16 : taggedBlock16 B382 tags382_6 = (-13583805864881091840000000000000) := by decide +kernel


theorem score382_17 : fastTagged37 B382 tags382_3 + 0 = (-7954505344860141848530443724800) := by decide +kernel


theorem score382_18 : taggedBlock18 B382 tags382_6 = (25628717127749218560000000000000) := by decide +kernel


theorem score382_19 : fastTagged43 B382 tags382_4 + 0 = (-21038267726943126037970746936320) := by decide +kernel


theorem score382_20 : taggedBlock20 B382 tags382_6 = (0) := by decide +kernel


theorem score382_21 : fastTagged48 B382 tags382_3 + 0 = (10084192875562760363450272492800) := by decide +kernel


theorem score382_22 : fastTagged49 B382 tags382_2 + 0 = (-9974133286689349794514595328000) := by decide +kernel


theorem score382_23 : taggedBlock23 B382 tags382_6 = (0) := by decide +kernel


theorem score382_24 : fastTagged51 B382 tags382_2 + 0 = (3114592278315354329435286220800) := by decide +kernel


theorem score382_25 : Erdos23Certificate89H8.block25 B382 = (-469615833846415872000000000000) := by decide +kernel


theorem score382_26 : taggedBlock26 B382 tags382_6 = (0) := by decide +kernel


theorem score382_27 : Erdos23Certificate89H8.compressedBlock27 B382 = (-5390298530828386560000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked382 : score (Erdos23Enumeration.matrix 8 0x65b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B382 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B382 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B382 x y = Erdos23Certificate89H8Core.B382 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B382 symmetric Erdos23Certificate89H8Core.tags382_2  Erdos23Certificate89H8Core.tags382_3  Erdos23Certificate89H8Core.tags382_4  Erdos23Certificate89H8Core.tags382_6
    Erdos23Certificate89H8Core.tagsOK382_2 Erdos23Certificate89H8Core.labelsOK382_2 Erdos23Certificate89H8Core.tagsOK382_3 Erdos23Certificate89H8Core.labelsOK382_3 Erdos23Certificate89H8Core.tagsOK382_4 Erdos23Certificate89H8Core.labelsOK382_4 Erdos23Certificate89H8Core.tagsOK382_6 Erdos23Certificate89H8Core.labelsOK382_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score382_0, Erdos23Certificate89H8Core.score382_1, Erdos23Certificate89H8Core.score382_2, Erdos23Certificate89H8Core.score382_3, Erdos23Certificate89H8Core.score382_4, Erdos23Certificate89H8Core.score382_5, Erdos23Certificate89H8Core.score382_6, Erdos23Certificate89H8Core.score382_7, Erdos23Certificate89H8Core.score382_8, Erdos23Certificate89H8Core.score382_9, Erdos23Certificate89H8Core.score382_10, Erdos23Certificate89H8Core.score382_11, Erdos23Certificate89H8Core.score382_12, Erdos23Certificate89H8Core.score382_13, Erdos23Certificate89H8Core.score382_14, Erdos23Certificate89H8Core.score382_15, Erdos23Certificate89H8Core.score382_16, Erdos23Certificate89H8Core.score382_17, Erdos23Certificate89H8Core.score382_18, Erdos23Certificate89H8Core.score382_19, Erdos23Certificate89H8Core.score382_20, Erdos23Certificate89H8Core.score382_21, Erdos23Certificate89H8Core.score382_22, Erdos23Certificate89H8Core.score382_23, Erdos23Certificate89H8Core.score382_24, Erdos23Certificate89H8Core.score382_25, Erdos23Certificate89H8Core.score382_26, Erdos23Certificate89H8Core.score382_27]
  decide +kernel

end Erdos23Certificate89H8
