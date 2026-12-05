import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B404 : Matrix 8 := fromRows 8 #[102, 153, 25, 102, 102, 25, 25, 2]

def tags404_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK404_2 : checkFootprintTags B404 2 tags404_2 = true := by decide +kernel
theorem labelsOK404_2 : checkTagLabels models2 tags404_2 = true := by decide +kernel

def tags404_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (3, [6, 0, 3]), (0, [0, 3, 7]), (3, [5, 0, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (3, [1, 3, 7]), (3, [4, 1, 5]), (3, [4, 1, 6]), (3, [1, 4, 7]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (3, [6, 3, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (1, [3, 5, 7]), (1, [3, 6, 7]), (3, [4, 5, 6]), (1, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK404_3 : checkFootprintTags B404 3 tags404_3 = true := by decide +kernel
theorem labelsOK404_3 : checkTagLabels models3 tags404_3 = true := by decide +kernel

def tags404_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (30, [0, 3, 1, 6]), (11, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (30, [0, 4, 1, 6]), (11, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 1, 7, 5]), (13, [0, 1, 7, 6]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (30, [0, 4, 2, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (11, [6, 0, 3, 4]), (0, [0, 3, 4, 7]), (30, [0, 3, 5, 6]), (3, [5, 0, 3, 7]), (3, [6, 0, 3, 7]), (30, [0, 4, 5, 6]), (3, [5, 0, 4, 7]), (3, [6, 0, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (11, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (11, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (1, [1, 7, 2, 6]), (30, [1, 5, 3, 4]), (30, [1, 6, 3, 4]), (11, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (13, [1, 3, 5, 7]), (13, [1, 3, 6, 7]), (11, [4, 1, 5, 6]), (13, [1, 4, 5, 7]), (13, [1, 4, 6, 7]), (1, [1, 7, 5, 6]), (30, [2, 5, 3, 4]), (30, [2, 6, 3, 4]), (3, [2, 3, 4, 7]), (11, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (3, [3, 2, 6, 7]), (11, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (3, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (30, [3, 4, 5, 6]), (3, [5, 3, 4, 7]), (3, [6, 3, 4, 7]), (3, [3, 5, 6, 7]), (3, [4, 5, 6, 7])]
theorem tagsOK404_4 : checkFootprintTags B404 4 tags404_4 = true := by decide +kernel
theorem labelsOK404_4 : checkTagLabels models4 tags404_4 = true := by decide +kernel

def tags404_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (7672, [0, 3, 4, 1, 2, 6]), (1246, [1, 2, 0, 3, 4, 7]), (3294, [0, 3, 1, 2, 5, 6]), (3302, [0, 3, 1, 7, 2, 5]), (3302, [0, 3, 1, 7, 2, 6]), (3294, [0, 4, 1, 2, 5, 6]), (3302, [0, 4, 1, 7, 2, 5]), (3302, [0, 4, 1, 7, 2, 6]), (1101, [0, 1, 7, 2, 5, 6]), (7672, [0, 3, 4, 1, 5, 6]), (1246, [1, 5, 0, 3, 4, 7]), (1246, [1, 6, 0, 3, 4, 7]), (3302, [0, 3, 1, 7, 5, 6]), (3302, [0, 4, 1, 7, 5, 6]), (7672, [0, 3, 4, 2, 5, 6]), (222, [2, 5, 0, 3, 4, 7]), (222, [2, 6, 0, 3, 4, 7]), (222, [0, 3, 2, 5, 6, 7]), (222, [0, 4, 2, 5, 6, 7]), (222, [5, 6, 0, 3, 4, 7]), (3294, [3, 4, 1, 2, 5, 6]), (3302, [3, 4, 1, 7, 2, 5]), (3302, [3, 4, 1, 7, 2, 6]), (1101, [3, 1, 7, 2, 5, 6]), (1101, [4, 1, 7, 2, 5, 6]), (3302, [3, 4, 1, 7, 5, 6]), (222, [3, 4, 2, 5, 6, 7])]
theorem tagsOK404_6 : checkFootprintTags B404 6 tags404_6 = true := by decide +kernel
theorem labelsOK404_6 : checkTagLabels models6 tags404_6 = true := by decide +kernel


theorem score404_0 : Erdos23Certificate89H8.block0 B404 = (-60412853434001080320000000000000) := by decide +kernel


theorem score404_1 : fastTagged1 B404 tags404_4 + 0 = (0) := by decide +kernel


theorem score404_2 : Erdos23Certificate89H8.independentPairScore B404 + (tg3 B404 tags404_6 + 0) = (0) := by decide +kernel


theorem score404_3 : fastTagged4 B404 tags404_4 + 0 = (1104976107711963839084474649600) := by decide +kernel


theorem score404_4 : taggedBlock4 B404 tags404_6 = (0) := by decide +kernel


theorem score404_5 : Erdos23Certificate89H8.block5 B404 = (-5440894577320688640000000000000) := by decide +kernel


theorem score404_6 : taggedBlock6 B404 tags404_6 = (-13686059188407852045431976960000) := by decide +kernel


theorem score404_7 : taggedBlock7 B404 tags404_6 = (0) := by decide +kernel


theorem score404_8 : fastTagged15 B404 tags404_4 + 0 = (16283779082196584425604962070400) := by decide +kernel


theorem score404_9 : taggedBlock9 B404 tags404_6 = (0) := by decide +kernel


theorem score404_10 : fastTagged21 B404 tags404_4 + 0 = (59300440745253557993893992211200) := by decide +kernel


theorem score404_11 : taggedBlock11 B404 tags404_6 = (-3248829667458144000000000000000) := by decide +kernel


theorem score404_12 : taggedBlock12 B404 tags404_6 = (-191117027506857883200000000000000) := by decide +kernel


theorem score404_13 : fastTagged29 B404 tags404_3 + 0 = (775291083364510476149367273600) := by decide +kernel


theorem score404_14 : fastTagged30 B404 tags404_4 + 0 = (1968532035583028646907054771200) := by decide +kernel


theorem score404_15 : fastTagged31 B404 tags404_4 + 0 = (17639858337863549807883681861120) := by decide +kernel


theorem score404_16 : taggedBlock16 B404 tags404_6 = (0) := by decide +kernel


theorem score404_17 : fastTagged37 B404 tags404_3 + 0 = (-8032667625232674432119877427200) := by decide +kernel


theorem score404_18 : taggedBlock18 B404 tags404_6 = (-7826895508331660228393143680000) := by decide +kernel


theorem score404_19 : fastTagged43 B404 tags404_4 + 0 = (72992367523660742772580954517760) := by decide +kernel


theorem score404_20 : taggedBlock20 B404 tags404_6 = (-22601729406599259840000000000000) := by decide +kernel


theorem score404_21 : fastTagged48 B404 tags404_3 + 0 = (-3413414387391653929807670716800) := by decide +kernel


theorem score404_22 : fastTagged49 B404 tags404_2 + 0 = (-5123701431027879525636326208000) := by decide +kernel


theorem score404_23 : taggedBlock23 B404 tags404_6 = (0) := by decide +kernel


theorem score404_24 : fastTagged51 B404 tags404_2 + 0 = (-4550135925214260360988126272000) := by decide +kernel


theorem score404_25 : Erdos23Certificate89H8.block25 B404 = (-47918200840003815552000000000000) := by decide +kernel


theorem score404_26 : taggedBlock26 B404 tags404_6 = (0) := by decide +kernel


theorem score404_27 : Erdos23Certificate89H8.compressedBlock27 B404 = (0) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked404 : score (Erdos23Enumeration.matrix 8 0x4ce5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B404 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B404 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B404 x y = Erdos23Certificate89H8Core.B404 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B404 symmetric Erdos23Certificate89H8Core.tags404_2  Erdos23Certificate89H8Core.tags404_3  Erdos23Certificate89H8Core.tags404_4  Erdos23Certificate89H8Core.tags404_6
    Erdos23Certificate89H8Core.tagsOK404_2 Erdos23Certificate89H8Core.labelsOK404_2 Erdos23Certificate89H8Core.tagsOK404_3 Erdos23Certificate89H8Core.labelsOK404_3 Erdos23Certificate89H8Core.tagsOK404_4 Erdos23Certificate89H8Core.labelsOK404_4 Erdos23Certificate89H8Core.tagsOK404_6 Erdos23Certificate89H8Core.labelsOK404_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score404_0, Erdos23Certificate89H8Core.score404_1, Erdos23Certificate89H8Core.score404_2, Erdos23Certificate89H8Core.score404_3, Erdos23Certificate89H8Core.score404_4, Erdos23Certificate89H8Core.score404_5, Erdos23Certificate89H8Core.score404_6, Erdos23Certificate89H8Core.score404_7, Erdos23Certificate89H8Core.score404_8, Erdos23Certificate89H8Core.score404_9, Erdos23Certificate89H8Core.score404_10, Erdos23Certificate89H8Core.score404_11, Erdos23Certificate89H8Core.score404_12, Erdos23Certificate89H8Core.score404_13, Erdos23Certificate89H8Core.score404_14, Erdos23Certificate89H8Core.score404_15, Erdos23Certificate89H8Core.score404_16, Erdos23Certificate89H8Core.score404_17, Erdos23Certificate89H8Core.score404_18, Erdos23Certificate89H8Core.score404_19, Erdos23Certificate89H8Core.score404_20, Erdos23Certificate89H8Core.score404_21, Erdos23Certificate89H8Core.score404_22, Erdos23Certificate89H8Core.score404_23, Erdos23Certificate89H8Core.score404_24, Erdos23Certificate89H8Core.score404_25, Erdos23Certificate89H8Core.score404_26, Erdos23Certificate89H8Core.score404_27]
  decide +kernel

end Erdos23Certificate89H8
