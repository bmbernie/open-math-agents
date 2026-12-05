import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B335 : Matrix 8 := fromRows 8 #[6, 121, 57, 6, 6, 6, 130, 64]

def tags335_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK335_2 : checkFootprintTags B335 2 tags335_2 = true := by decide +kernel
theorem labelsOK335_2 : checkTagLabels models2 tags335_2 = true := by decide +kernel

def tags335_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (3, [6, 1, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (1, [6, 7, 3]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK335_3 : checkFootprintTags B335 3 tags335_3 = true := by decide +kernel
theorem labelsOK335_3 : checkTagLabels models3 tags335_3 = true := by decide +kernel

def tags335_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (13, [1, 6, 7, 0]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (12, [0, 6, 7, 2]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (1, [6, 7, 0, 3]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (1, [6, 7, 0, 4]), (1, [6, 7, 0, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (13, [1, 3, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (13, [1, 4, 2, 6]), (3, [4, 1, 2, 7]), (13, [1, 5, 2, 6]), (3, [5, 1, 2, 7]), (3, [6, 1, 7, 2]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (13, [1, 6, 7, 3]), (11, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (13, [1, 6, 7, 4]), (13, [1, 6, 7, 5]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (12, [2, 6, 7, 3]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (12, [2, 6, 7, 5]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (1, [6, 7, 3, 4]), (1, [6, 7, 3, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK335_4 : checkFootprintTags B335 4 tags335_4 = true := by decide +kernel
theorem labelsOK335_4 : checkTagLabels models4 tags335_4 = true := by decide +kernel

def tags335_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (1246, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (1246, [1, 2, 0, 3, 5, 6]), (222, [1, 2, 0, 3, 5, 7]), (3298, [1, 2, 6, 7, 0, 3]), (1246, [1, 2, 0, 4, 5, 6]), (222, [1, 2, 0, 4, 5, 7]), (3298, [1, 2, 6, 7, 0, 4]), (3298, [1, 2, 6, 7, 0, 5]), (1099, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (1101, [1, 6, 7, 0, 3, 4]), (1101, [1, 6, 7, 0, 3, 5]), (1101, [1, 6, 7, 0, 4, 5]), (75, [2, 0, 3, 4, 5, 6]), (75, [2, 0, 3, 4, 5, 7]), (1100, [2, 6, 7, 0, 3, 4]), (1100, [2, 6, 7, 0, 3, 5]), (1100, [2, 6, 7, 0, 4, 5]), (1, [6, 7, 0, 3, 4, 5]), (1246, [1, 2, 3, 4, 5, 6]), (222, [1, 2, 3, 4, 5, 7]), (3298, [1, 2, 6, 7, 3, 4]), (3298, [1, 2, 6, 7, 3, 5]), (3298, [1, 2, 6, 7, 4, 5]), (1101, [1, 6, 7, 3, 4, 5]), (1100, [2, 6, 7, 3, 4, 5])]
theorem tagsOK335_6 : checkFootprintTags B335 6 tags335_6 = true := by decide +kernel
theorem labelsOK335_6 : checkTagLabels models6 tags335_6 = true := by decide +kernel


theorem score335_0 : Erdos23Certificate89H8.block0 B335 = (-21796682915108344320000000000000) := by decide +kernel


theorem score335_1 : fastTagged1 B335 tags335_4 + 0 = (8069355498570545803029614208000) := by decide +kernel


theorem score335_2 : Erdos23Certificate89H8.independentPairScore B335 + (tg3 B335 tags335_6 + 0) = (0) := by decide +kernel


theorem score335_3 : fastTagged4 B335 tags335_4 + 0 = (-6221884759642416144950451936000) := by decide +kernel


theorem score335_4 : taggedBlock4 B335 tags335_6 = (0) := by decide +kernel


theorem score335_5 : Erdos23Certificate89H8.block5 B335 = (366811554384253440000000000000) := by decide +kernel


theorem score335_6 : taggedBlock6 B335 tags335_6 = (-41169740022207347366627513856000) := by decide +kernel


theorem score335_7 : taggedBlock7 B335 tags335_6 = (0) := by decide +kernel


theorem score335_8 : fastTagged15 B335 tags335_4 + 0 = (20716119178167387233026870502400) := by decide +kernel


theorem score335_9 : taggedBlock9 B335 tags335_6 = (0) := by decide +kernel


theorem score335_10 : fastTagged21 B335 tags335_4 + 0 = (12250981611390799135992636518400) := by decide +kernel


theorem score335_11 : taggedBlock11 B335 tags335_6 = (-32828966380221744406706613504000) := by decide +kernel


theorem score335_12 : taggedBlock12 B335 tags335_6 = (0) := by decide +kernel


theorem score335_13 : fastTagged29 B335 tags335_3 + 0 = (-6640752115994735350057461523200) := by decide +kernel


theorem score335_14 : fastTagged30 B335 tags335_4 + 0 = (5196109628143399067987835202560) := by decide +kernel


theorem score335_15 : fastTagged31 B335 tags335_4 + 0 = (-5319255602262727492788759528960) := by decide +kernel


theorem score335_16 : taggedBlock16 B335 tags335_6 = (-13822505540988627171887573760000) := by decide +kernel


theorem score335_17 : fastTagged37 B335 tags335_3 + 0 = (-26475372976107283546189101753600) := by decide +kernel


theorem score335_18 : taggedBlock18 B335 tags335_6 = (-14737771380007146240000000000000) := by decide +kernel


theorem score335_19 : fastTagged43 B335 tags335_4 + 0 = (-7216332917173711722111699095040) := by decide +kernel


theorem score335_20 : taggedBlock20 B335 tags335_6 = (87943852778419693440000000000000) := by decide +kernel


theorem score335_21 : fastTagged48 B335 tags335_3 + 0 = (27350628660117770372945612524800) := by decide +kernel


theorem score335_22 : fastTagged49 B335 tags335_2 + 0 = (-1658927358141714127772851392000) := by decide +kernel


theorem score335_23 : taggedBlock23 B335 tags335_6 = (0) := by decide +kernel


theorem score335_24 : fastTagged51 B335 tags335_2 + 0 = (101199335616843758704259942400) := by decide +kernel


theorem score335_25 : Erdos23Certificate89H8.block25 B335 = (14438280350282874624000000000000) := by decide +kernel


theorem score335_26 : taggedBlock26 B335 tags335_6 = (2298803785206223680000000000000) := by decide +kernel


theorem score335_27 : Erdos23Certificate89H8.compressedBlock27 B335 = (-951229152499127040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked335 : score (Erdos23Enumeration.matrix 8 0x80119b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B335 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B335 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B335 x y = Erdos23Certificate89H8Core.B335 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B335 symmetric Erdos23Certificate89H8Core.tags335_2  Erdos23Certificate89H8Core.tags335_3  Erdos23Certificate89H8Core.tags335_4  Erdos23Certificate89H8Core.tags335_6
    Erdos23Certificate89H8Core.tagsOK335_2 Erdos23Certificate89H8Core.labelsOK335_2 Erdos23Certificate89H8Core.tagsOK335_3 Erdos23Certificate89H8Core.labelsOK335_3 Erdos23Certificate89H8Core.tagsOK335_4 Erdos23Certificate89H8Core.labelsOK335_4 Erdos23Certificate89H8Core.tagsOK335_6 Erdos23Certificate89H8Core.labelsOK335_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score335_0, Erdos23Certificate89H8Core.score335_1, Erdos23Certificate89H8Core.score335_2, Erdos23Certificate89H8Core.score335_3, Erdos23Certificate89H8Core.score335_4, Erdos23Certificate89H8Core.score335_5, Erdos23Certificate89H8Core.score335_6, Erdos23Certificate89H8Core.score335_7, Erdos23Certificate89H8Core.score335_8, Erdos23Certificate89H8Core.score335_9, Erdos23Certificate89H8Core.score335_10, Erdos23Certificate89H8Core.score335_11, Erdos23Certificate89H8Core.score335_12, Erdos23Certificate89H8Core.score335_13, Erdos23Certificate89H8Core.score335_14, Erdos23Certificate89H8Core.score335_15, Erdos23Certificate89H8Core.score335_16, Erdos23Certificate89H8Core.score335_17, Erdos23Certificate89H8Core.score335_18, Erdos23Certificate89H8Core.score335_19, Erdos23Certificate89H8Core.score335_20, Erdos23Certificate89H8Core.score335_21, Erdos23Certificate89H8Core.score335_22, Erdos23Certificate89H8Core.score335_23, Erdos23Certificate89H8Core.score335_24, Erdos23Certificate89H8Core.score335_25, Erdos23Certificate89H8Core.score335_26, Erdos23Certificate89H8Core.score335_27]
  decide +kernel

end Erdos23Certificate89H8
