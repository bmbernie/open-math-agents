import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B387 : Matrix 8 := fromRows 8 #[102, 25, 25, 166, 38, 25, 1, 8]

def tags387_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK387_2 : checkFootprintTags B387 2 tags387_2 = true := by decide +kernel
theorem labelsOK387_2 : checkTagLabels models2 tags387_2 = true := by decide +kernel

def tags387_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [3, 7, 0]), (3, [5, 0, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (3, [3, 2, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 7, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (1, [3, 7, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK387_3 : checkFootprintTags B387 3 tags387_3 = true := by decide +kernel
theorem labelsOK387_3 : checkTagLabels models3 tags387_3 = true := by decide +kernel

def tags387_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (13, [1, 3, 7, 0]), (30, [0, 4, 1, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (13, [2, 3, 7, 0]), (30, [0, 4, 2, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (1, [3, 7, 0, 4]), (13, [0, 5, 3, 6]), (13, [3, 5, 0, 7]), (12, [0, 3, 7, 6]), (13, [0, 5, 4, 6]), (3, [5, 0, 4, 7]), (1, [0, 6, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (11, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (30, [1, 5, 3, 4]), (3, [1, 3, 4, 6]), (13, [1, 3, 7, 4]), (3, [3, 1, 5, 6]), (11, [3, 1, 5, 7]), (3, [3, 1, 7, 6]), (3, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (30, [2, 5, 3, 4]), (3, [2, 3, 4, 6]), (13, [2, 3, 7, 4]), (3, [3, 2, 5, 6]), (11, [3, 2, 5, 7]), (3, [3, 2, 7, 6]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (3, [5, 3, 4, 6]), (13, [3, 5, 4, 7]), (1, [3, 7, 4, 6]), (3, [3, 5, 7, 6]), (1, [4, 5, 6, 7])]
theorem tagsOK387_4 : checkFootprintTags B387 4 tags387_4 = true := by decide +kernel
theorem labelsOK387_4 : checkTagLabels models4 tags387_4 = true := by decide +kernel

def tags387_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (3302, [1, 2, 3, 7, 0, 4]), (1246, [0, 3, 1, 2, 5, 6]), (1246, [3, 0, 1, 2, 5, 7]), (1182, [0, 3, 1, 2, 7, 6]), (1246, [0, 4, 1, 2, 5, 6]), (222, [0, 4, 1, 2, 5, 7]), (94, [0, 4, 1, 2, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (3302, [1, 5, 0, 6, 3, 4]), (3302, [1, 5, 3, 7, 0, 4]), (1187, [1, 0, 3, 7, 6, 4]), (1182, [0, 3, 1, 5, 7, 6]), (94, [0, 4, 1, 5, 6, 7]), (3302, [2, 5, 0, 6, 3, 4]), (3302, [2, 5, 3, 7, 0, 4]), (1187, [2, 0, 3, 7, 6, 4]), (1182, [0, 3, 2, 5, 7, 6]), (94, [0, 4, 2, 5, 6, 7]), (1187, [5, 0, 3, 7, 6, 4]), (222, [3, 4, 1, 2, 5, 6]), (1246, [3, 4, 1, 2, 5, 7]), (94, [3, 4, 1, 2, 7, 6]), (75, [3, 1, 2, 5, 7, 6]), (11, [4, 1, 2, 5, 6, 7]), (94, [3, 4, 1, 5, 7, 6]), (94, [3, 4, 2, 5, 7, 6])]
theorem tagsOK387_6 : checkFootprintTags B387 6 tags387_6 = true := by decide +kernel
theorem labelsOK387_6 : checkTagLabels models6 tags387_6 = true := by decide +kernel


theorem score387_0 : Erdos23Certificate89H8.block0 B387 = (-34668739754739256320000000000000) := by decide +kernel


theorem score387_1 : fastTagged1 B387 tags387_4 + 0 = (-4560115762368768529155182169600) := by decide +kernel


theorem score387_2 : Erdos23Certificate89H8.independentPairScore B387 + (tg3 B387 tags387_6 + 0) = (0) := by decide +kernel


theorem score387_3 : fastTagged4 B387 tags387_4 + 0 = (-2829991558269626250212822820480) := by decide +kernel


theorem score387_4 : taggedBlock4 B387 tags387_6 = (0) := by decide +kernel


theorem score387_5 : Erdos23Certificate89H8.block5 B387 = (10917476389290240000000000000) := by decide +kernel


theorem score387_6 : taggedBlock6 B387 tags387_6 = (-9457558727258842417183716288000) := by decide +kernel


theorem score387_7 : taggedBlock7 B387 tags387_6 = (0) := by decide +kernel


theorem score387_8 : fastTagged15 B387 tags387_4 + 0 = (21732060359827796838616948625280) := by decide +kernel


theorem score387_9 : taggedBlock9 B387 tags387_6 = (0) := by decide +kernel


theorem score387_10 : fastTagged21 B387 tags387_4 + 0 = (-505374928398621192800292687360) := by decide +kernel


theorem score387_11 : taggedBlock11 B387 tags387_6 = (9325872680838658560000000000000) := by decide +kernel


theorem score387_12 : taggedBlock12 B387 tags387_6 = (-51163344391777833600000000000000) := by decide +kernel


theorem score387_13 : fastTagged29 B387 tags387_3 + 0 = (1495374828123227497322969030400) := by decide +kernel


theorem score387_14 : fastTagged30 B387 tags387_4 + 0 = (273843095258524501976328437760) := by decide +kernel


theorem score387_15 : fastTagged31 B387 tags387_4 + 0 = (11602677683391663247154887668480) := by decide +kernel


theorem score387_16 : taggedBlock16 B387 tags387_6 = (-2039807201508679680000000000000) := by decide +kernel


theorem score387_17 : fastTagged37 B387 tags387_3 + 0 = (4511815875339248452231225555200) := by decide +kernel


theorem score387_18 : taggedBlock18 B387 tags387_6 = (27385812042384900490400399616000) := by decide +kernel


theorem score387_19 : fastTagged43 B387 tags387_4 + 0 = (-15413766652725227915354610531840) := by decide +kernel


theorem score387_20 : taggedBlock20 B387 tags387_6 = (74939494907705662080000000000000) := by decide +kernel


theorem score387_21 : fastTagged48 B387 tags387_3 + 0 = (-8603132969626541152719516172800) := by decide +kernel


theorem score387_22 : fastTagged49 B387 tags387_2 + 0 = (4505178032615715375771408096000) := by decide +kernel


theorem score387_23 : taggedBlock23 B387 tags387_6 = (0) := by decide +kernel


theorem score387_24 : fastTagged51 B387 tags387_2 + 0 = (2167207587756705535181105011200) := by decide +kernel


theorem score387_25 : Erdos23Certificate89H8.block25 B387 = (-28081733201759647872000000000000) := by decide +kernel


theorem score387_26 : taggedBlock26 B387 tags387_6 = (0) := by decide +kernel


theorem score387_27 : Erdos23Certificate89H8.compressedBlock27 B387 = (-726814360052605440000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked387 : score (Erdos23Enumeration.matrix 8 0x100e5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B387 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B387 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B387 x y = Erdos23Certificate89H8Core.B387 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B387 symmetric Erdos23Certificate89H8Core.tags387_2  Erdos23Certificate89H8Core.tags387_3  Erdos23Certificate89H8Core.tags387_4  Erdos23Certificate89H8Core.tags387_6
    Erdos23Certificate89H8Core.tagsOK387_2 Erdos23Certificate89H8Core.labelsOK387_2 Erdos23Certificate89H8Core.tagsOK387_3 Erdos23Certificate89H8Core.labelsOK387_3 Erdos23Certificate89H8Core.tagsOK387_4 Erdos23Certificate89H8Core.labelsOK387_4 Erdos23Certificate89H8Core.tagsOK387_6 Erdos23Certificate89H8Core.labelsOK387_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score387_0, Erdos23Certificate89H8Core.score387_1, Erdos23Certificate89H8Core.score387_2, Erdos23Certificate89H8Core.score387_3, Erdos23Certificate89H8Core.score387_4, Erdos23Certificate89H8Core.score387_5, Erdos23Certificate89H8Core.score387_6, Erdos23Certificate89H8Core.score387_7, Erdos23Certificate89H8Core.score387_8, Erdos23Certificate89H8Core.score387_9, Erdos23Certificate89H8Core.score387_10, Erdos23Certificate89H8Core.score387_11, Erdos23Certificate89H8Core.score387_12, Erdos23Certificate89H8Core.score387_13, Erdos23Certificate89H8Core.score387_14, Erdos23Certificate89H8Core.score387_15, Erdos23Certificate89H8Core.score387_16, Erdos23Certificate89H8Core.score387_17, Erdos23Certificate89H8Core.score387_18, Erdos23Certificate89H8Core.score387_19, Erdos23Certificate89H8Core.score387_20, Erdos23Certificate89H8Core.score387_21, Erdos23Certificate89H8Core.score387_22, Erdos23Certificate89H8Core.score387_23, Erdos23Certificate89H8Core.score387_24, Erdos23Certificate89H8Core.score387_25, Erdos23Certificate89H8Core.score387_26, Erdos23Certificate89H8Core.score387_27]
  decide +kernel

end Erdos23Certificate89H8
