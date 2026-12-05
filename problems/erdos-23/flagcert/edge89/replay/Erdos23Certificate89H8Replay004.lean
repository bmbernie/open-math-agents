import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B4 : Matrix 8 := fromRows 8 #[2, 1, 8, 4, 32, 16, 128, 64]

def tags4_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK4_2 : checkFootprintTags B4 2 tags4_2 = true := by decide +kernel
theorem labelsOK4_2 : checkTagLabels models2 tags4_2 = true := by decide +kernel

def tags4_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (0, [0, 2, 4]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (1, [6, 7, 0]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (1, [6, 7, 1]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK4_3 : checkFootprintTags B4 3 tags4_3 = true := by decide +kernel
theorem labelsOK4_3 : checkTagLabels models3 tags4_3 = true := by decide +kernel

def tags4_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (1, [0, 1, 2, 4]), (1, [0, 1, 2, 5]), (1, [0, 1, 2, 6]), (1, [0, 1, 2, 7]), (1, [0, 1, 3, 4]), (1, [0, 1, 3, 5]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (12, [0, 6, 7, 1]), (1, [2, 3, 0, 4]), (1, [2, 3, 0, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (1, [4, 5, 0, 2]), (0, [0, 2, 4, 6]), (0, [0, 2, 4, 7]), (0, [0, 2, 5, 6]), (0, [0, 2, 5, 7]), (1, [6, 7, 0, 2]), (1, [4, 5, 0, 3]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (1, [6, 7, 0, 3]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (1, [6, 7, 0, 4]), (1, [6, 7, 0, 5]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (1, [4, 5, 1, 2]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (1, [4, 5, 1, 3]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (1, [6, 7, 1, 3]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (1, [6, 7, 1, 4]), (1, [6, 7, 1, 5]), (12, [2, 4, 5, 3]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (12, [2, 6, 7, 3]), (1, [4, 5, 2, 6]), (1, [4, 5, 2, 7]), (1, [6, 7, 2, 4]), (1, [6, 7, 2, 5]), (1, [4, 5, 3, 6]), (1, [4, 5, 3, 7]), (1, [6, 7, 3, 4]), (1, [6, 7, 3, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK4_4 : checkFootprintTags B4 4 tags4_4 = true := by decide +kernel
theorem labelsOK4_4 : checkTagLabels models4 tags4_4 = true := by decide +kernel

def tags4_6 : List (RootTag 8) := [(1184, [0, 2, 4, 5, 3, 1]), (12, [0, 2, 3, 1, 4, 6]), (12, [0, 2, 3, 1, 4, 7]), (12, [0, 2, 3, 1, 5, 6]), (12, [0, 2, 3, 1, 5, 7]), (1184, [0, 2, 6, 7, 3, 1]), (12, [0, 4, 5, 1, 2, 6]), (12, [0, 4, 5, 1, 2, 7]), (12, [0, 6, 7, 1, 2, 4]), (12, [0, 6, 7, 1, 2, 5]), (12, [0, 4, 5, 1, 3, 6]), (12, [0, 4, 5, 1, 3, 7]), (12, [0, 6, 7, 1, 3, 4]), (12, [0, 6, 7, 1, 3, 5]), (1184, [0, 4, 6, 7, 5, 1]), (12, [2, 4, 5, 3, 0, 6]), (12, [2, 4, 5, 3, 0, 7]), (12, [2, 6, 7, 3, 0, 4]), (12, [2, 6, 7, 3, 0, 5]), (12, [4, 6, 7, 5, 0, 2]), (12, [4, 6, 7, 5, 0, 3]), (12, [2, 4, 5, 3, 1, 6]), (12, [2, 4, 5, 3, 1, 7]), (12, [2, 6, 7, 3, 1, 4]), (12, [2, 6, 7, 3, 1, 5]), (12, [4, 6, 7, 5, 1, 2]), (12, [4, 6, 7, 5, 1, 3]), (1184, [2, 4, 6, 7, 5, 3])]
theorem tagsOK4_6 : checkFootprintTags B4 6 tags4_6 = true := by decide +kernel
theorem labelsOK4_6 : checkTagLabels models6 tags4_6 = true := by decide +kernel


theorem score4_0 : Erdos23Certificate89H8.block0 B4 = (55435658122677127680000000000000) := by decide +kernel


theorem score4_1 : fastTagged1 B4 tags4_4 + 0 = (120880890649799712471702994974720) := by decide +kernel


theorem score4_2 : Erdos23Certificate89H8.independentPairScore B4 + (tg3 B4 tags4_6 + 0) = (188195937608560697721391546368000) := by decide +kernel


theorem score4_3 : fastTagged4 B4 tags4_4 + 0 = (-41086428786151476413196143001600) := by decide +kernel


theorem score4_4 : taggedBlock4 B4 tags4_6 = (0) := by decide +kernel


theorem score4_5 : Erdos23Certificate89H8.block5 B4 = (0) := by decide +kernel


theorem score4_6 : taggedBlock6 B4 tags4_6 = (-212166888968122160696624512512000) := by decide +kernel


theorem score4_7 : taggedBlock7 B4 tags4_6 = (0) := by decide +kernel


theorem score4_8 : fastTagged15 B4 tags4_4 + 0 = (0) := by decide +kernel


theorem score4_9 : taggedBlock9 B4 tags4_6 = (0) := by decide +kernel


theorem score4_10 : fastTagged21 B4 tags4_4 + 0 = (0) := by decide +kernel


theorem score4_11 : taggedBlock11 B4 tags4_6 = (0) := by decide +kernel


theorem score4_12 : taggedBlock12 B4 tags4_6 = (0) := by decide +kernel


theorem score4_13 : fastTagged29 B4 tags4_3 + 0 = (0) := by decide +kernel


theorem score4_14 : fastTagged30 B4 tags4_4 + 0 = (-49285578086360223906894360145920) := by decide +kernel


theorem score4_15 : fastTagged31 B4 tags4_4 + 0 = (0) := by decide +kernel


theorem score4_16 : taggedBlock16 B4 tags4_6 = (0) := by decide +kernel


theorem score4_17 : fastTagged37 B4 tags4_3 + 0 = (53998676156847694890568166092800) := by decide +kernel


theorem score4_18 : taggedBlock18 B4 tags4_6 = (0) := by decide +kernel


theorem score4_19 : fastTagged43 B4 tags4_4 + 0 = (0) := by decide +kernel


theorem score4_20 : taggedBlock20 B4 tags4_6 = (0) := by decide +kernel


theorem score4_21 : fastTagged48 B4 tags4_3 + 0 = (-14134769639839338733672379596800) := by decide +kernel


theorem score4_22 : fastTagged49 B4 tags4_2 + 0 = (-10350387958265378167866365952000) := by decide +kernel


theorem score4_23 : taggedBlock23 B4 tags4_6 = (0) := by decide +kernel


theorem score4_24 : fastTagged51 B4 tags4_2 + 0 = (0) := by decide +kernel


theorem score4_25 : Erdos23Certificate89H8.block25 B4 = (-91575604125815749632000000000000) := by decide +kernel


theorem score4_26 : taggedBlock26 B4 tags4_6 = (0) := by decide +kernel


theorem score4_27 : Erdos23Certificate89H8.compressedBlock27 B4 = (0) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked4 : score (Erdos23Enumeration.matrix 8 0x8004021) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B4 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B4 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B4 x y = Erdos23Certificate89H8Core.B4 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B4 symmetric Erdos23Certificate89H8Core.tags4_2  Erdos23Certificate89H8Core.tags4_3  Erdos23Certificate89H8Core.tags4_4  Erdos23Certificate89H8Core.tags4_6
    Erdos23Certificate89H8Core.tagsOK4_2 Erdos23Certificate89H8Core.labelsOK4_2 Erdos23Certificate89H8Core.tagsOK4_3 Erdos23Certificate89H8Core.labelsOK4_3 Erdos23Certificate89H8Core.tagsOK4_4 Erdos23Certificate89H8Core.labelsOK4_4 Erdos23Certificate89H8Core.tagsOK4_6 Erdos23Certificate89H8Core.labelsOK4_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score4_0, Erdos23Certificate89H8Core.score4_1, Erdos23Certificate89H8Core.score4_2, Erdos23Certificate89H8Core.score4_3, Erdos23Certificate89H8Core.score4_4, Erdos23Certificate89H8Core.score4_5, Erdos23Certificate89H8Core.score4_6, Erdos23Certificate89H8Core.score4_7, Erdos23Certificate89H8Core.score4_8, Erdos23Certificate89H8Core.score4_9, Erdos23Certificate89H8Core.score4_10, Erdos23Certificate89H8Core.score4_11, Erdos23Certificate89H8Core.score4_12, Erdos23Certificate89H8Core.score4_13, Erdos23Certificate89H8Core.score4_14, Erdos23Certificate89H8Core.score4_15, Erdos23Certificate89H8Core.score4_16, Erdos23Certificate89H8Core.score4_17, Erdos23Certificate89H8Core.score4_18, Erdos23Certificate89H8Core.score4_19, Erdos23Certificate89H8Core.score4_20, Erdos23Certificate89H8Core.score4_21, Erdos23Certificate89H8Core.score4_22, Erdos23Certificate89H8Core.score4_23, Erdos23Certificate89H8Core.score4_24, Erdos23Certificate89H8Core.score4_25, Erdos23Certificate89H8Core.score4_26, Erdos23Certificate89H8Core.score4_27]
  decide +kernel

end Erdos23Certificate89H8
