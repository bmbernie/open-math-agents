import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B333 : Matrix 8 := fromRows 8 #[6, 249, 57, 6, 6, 6, 2, 2]

def tags333_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK333_2 : checkFootprintTags B333 2 tags333_2 = true := by decide +kernel
theorem labelsOK333_2 : checkTagLabels models2 tags333_2 = true := by decide +kernel

def tags333_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (1, [1, 6, 2]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (3, [1, 4, 7]), (3, [1, 5, 6]), (3, [1, 5, 7]), (3, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK333_3 : checkFootprintTags B333 3 tags333_3 = true := by decide +kernel
theorem labelsOK333_3 : checkTagLabels models3 tags333_3 = true := by decide +kernel

def tags333_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (13, [0, 1, 6, 2]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (11, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (11, [1, 0, 5, 7]), (11, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (13, [1, 3, 2, 6]), (13, [1, 3, 2, 7]), (30, [1, 2, 4, 5]), (13, [1, 4, 2, 6]), (13, [1, 4, 2, 7]), (13, [1, 5, 2, 6]), (13, [1, 5, 2, 7]), (3, [1, 6, 7, 2]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (11, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (11, [1, 4, 5, 7]), (11, [1, 4, 6, 7]), (11, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK333_4 : checkFootprintTags B333 4 tags333_4 = true := by decide +kernel
theorem labelsOK333_4 : checkTagLabels models4 tags333_4 = true := by decide +kernel

def tags333_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (1246, [1, 2, 0, 3, 4, 6]), (1246, [1, 2, 0, 3, 4, 7]), (1246, [1, 2, 0, 3, 5, 6]), (1246, [1, 2, 0, 3, 5, 7]), (1118, [1, 2, 0, 3, 6, 7]), (1246, [1, 2, 0, 4, 5, 6]), (1246, [1, 2, 0, 4, 5, 7]), (1118, [1, 2, 0, 4, 6, 7]), (1118, [1, 2, 0, 5, 6, 7]), (1099, [1, 0, 3, 4, 5, 6]), (1099, [1, 0, 3, 4, 5, 7]), (1099, [1, 0, 3, 4, 6, 7]), (1099, [1, 0, 3, 5, 6, 7]), (1099, [1, 0, 4, 5, 6, 7]), (75, [2, 0, 3, 4, 5, 6]), (75, [2, 0, 3, 4, 5, 7]), (11, [2, 0, 3, 4, 6, 7]), (11, [2, 0, 3, 5, 6, 7]), (11, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (1246, [1, 2, 3, 4, 5, 6]), (1246, [1, 2, 3, 4, 5, 7]), (1118, [1, 2, 3, 4, 6, 7]), (1118, [1, 2, 3, 5, 6, 7]), (1118, [1, 2, 4, 5, 6, 7]), (1099, [1, 3, 4, 5, 6, 7]), (11, [2, 3, 4, 5, 6, 7])]
theorem tagsOK333_6 : checkFootprintTags B333 6 tags333_6 = true := by decide +kernel
theorem labelsOK333_6 : checkTagLabels models6 tags333_6 = true := by decide +kernel


theorem score333_0 : Erdos23Certificate89H8.block0 B333 = (-21796682915108344320000000000000) := by decide +kernel


theorem score333_1 : fastTagged1 B333 tags333_4 + 0 = (0) := by decide +kernel


theorem score333_2 : Erdos23Certificate89H8.independentPairScore B333 + (tg3 B333 tags333_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score333_3 : fastTagged4 B333 tags333_4 + 0 = (2827358551616418861554645637120) := by decide +kernel


theorem score333_4 : taggedBlock4 B333 tags333_6 = (0) := by decide +kernel


theorem score333_5 : Erdos23Certificate89H8.block5 B333 = (837710876494356480000000000000) := by decide +kernel


theorem score333_6 : taggedBlock6 B333 tags333_6 = (0) := by decide +kernel


theorem score333_7 : taggedBlock7 B333 tags333_6 = (0) := by decide +kernel


theorem score333_8 : fastTagged15 B333 tags333_4 + 0 = (111322718182884303645589780392960) := by decide +kernel


theorem score333_9 : taggedBlock9 B333 tags333_6 = (0) := by decide +kernel


theorem score333_10 : fastTagged21 B333 tags333_4 + 0 = (7347604623178822401778283520000) := by decide +kernel


theorem score333_11 : taggedBlock11 B333 tags333_6 = (5738601245312517120000000000000) := by decide +kernel


theorem score333_12 : taggedBlock12 B333 tags333_6 = (0) := by decide +kernel


theorem score333_13 : fastTagged29 B333 tags333_3 + 0 = (15959411595783005739230318400000) := by decide +kernel


theorem score333_14 : fastTagged30 B333 tags333_4 + 0 = (-40657958835917105306964378931200) := by decide +kernel


theorem score333_15 : fastTagged31 B333 tags333_4 + 0 = (-14979698558723477035816167029760) := by decide +kernel


theorem score333_16 : taggedBlock16 B333 tags333_6 = (0) := by decide +kernel


theorem score333_17 : fastTagged37 B333 tags333_3 + 0 = (37173426744696094854467670758400) := by decide +kernel


theorem score333_18 : taggedBlock18 B333 tags333_6 = (1216300783542324480000000000000) := by decide +kernel


theorem score333_19 : fastTagged43 B333 tags333_4 + 0 = (2818231989876591729990254576640) := by decide +kernel


theorem score333_20 : taggedBlock20 B333 tags333_6 = (-5845428164820625920000000000000) := by decide +kernel


theorem score333_21 : fastTagged48 B333 tags333_3 + 0 = (-15399352144716843351345121440000) := by decide +kernel


theorem score333_22 : fastTagged49 B333 tags333_2 + 0 = (8081409966182251973772708672000) := by decide +kernel


theorem score333_23 : taggedBlock23 B333 tags333_6 = (-10935085222176192000000000000000) := by decide +kernel


theorem score333_24 : fastTagged51 B333 tags333_2 + 0 = (16368353932594969899448117401600) := by decide +kernel


theorem score333_25 : Erdos23Certificate89H8.block25 B333 = (21756323470133742336000000000000) := by decide +kernel


theorem score333_26 : taggedBlock26 B333 tags333_6 = (-26892855240631712640000000000000) := by decide +kernel


theorem score333_27 : Erdos23Certificate89H8.compressedBlock27 B333 = (-37930443435574018560000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked333 : score (Erdos23Enumeration.matrix 8 0x4119b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B333 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B333 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B333 x y = Erdos23Certificate89H8Core.B333 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B333 symmetric Erdos23Certificate89H8Core.tags333_2  Erdos23Certificate89H8Core.tags333_3  Erdos23Certificate89H8Core.tags333_4  Erdos23Certificate89H8Core.tags333_6
    Erdos23Certificate89H8Core.tagsOK333_2 Erdos23Certificate89H8Core.labelsOK333_2 Erdos23Certificate89H8Core.tagsOK333_3 Erdos23Certificate89H8Core.labelsOK333_3 Erdos23Certificate89H8Core.tagsOK333_4 Erdos23Certificate89H8Core.labelsOK333_4 Erdos23Certificate89H8Core.tagsOK333_6 Erdos23Certificate89H8Core.labelsOK333_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score333_0, Erdos23Certificate89H8Core.score333_1, Erdos23Certificate89H8Core.score333_2, Erdos23Certificate89H8Core.score333_3, Erdos23Certificate89H8Core.score333_4, Erdos23Certificate89H8Core.score333_5, Erdos23Certificate89H8Core.score333_6, Erdos23Certificate89H8Core.score333_7, Erdos23Certificate89H8Core.score333_8, Erdos23Certificate89H8Core.score333_9, Erdos23Certificate89H8Core.score333_10, Erdos23Certificate89H8Core.score333_11, Erdos23Certificate89H8Core.score333_12, Erdos23Certificate89H8Core.score333_13, Erdos23Certificate89H8Core.score333_14, Erdos23Certificate89H8Core.score333_15, Erdos23Certificate89H8Core.score333_16, Erdos23Certificate89H8Core.score333_17, Erdos23Certificate89H8Core.score333_18, Erdos23Certificate89H8Core.score333_19, Erdos23Certificate89H8Core.score333_20, Erdos23Certificate89H8Core.score333_21, Erdos23Certificate89H8Core.score333_22, Erdos23Certificate89H8Core.score333_23, Erdos23Certificate89H8Core.score333_24, Erdos23Certificate89H8Core.score333_25, Erdos23Certificate89H8Core.score333_26, Erdos23Certificate89H8Core.score333_27]
  decide +kernel

end Erdos23Certificate89H8
