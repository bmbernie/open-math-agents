import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B352 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 6, 9, 0, 0]

def tags352_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK352_2 : checkFootprintTags B352 2 tags352_2 = true := by decide +kernel
theorem labelsOK352_2 : checkTagLabels models2 tags352_2 = true := by decide +kernel

def tags352_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK352_3 : checkFootprintTags B352 3 tags352_3 = true := by decide +kernel
theorem labelsOK352_3 : checkTagLabels models3 tags352_3 = true := by decide +kernel

def tags352_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (1, [0, 5, 4, 6]), (1, [0, 5, 4, 7]), (0, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (1, [1, 4, 5, 6]), (1, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 5, 4, 6]), (1, [3, 5, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK352_4 : checkFootprintTags B352 4 tags352_4 = true := by decide +kernel
theorem labelsOK352_4 : checkTagLabels models4 tags352_4 = true := by decide +kernel

def tags352_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (222, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (30, [0, 3, 1, 2, 6, 7]), (94, [0, 4, 1, 2, 5, 6]), (94, [0, 4, 1, 2, 5, 7]), (30, [0, 4, 1, 2, 6, 7]), (11, [0, 1, 2, 5, 6, 7]), (94, [1, 5, 0, 3, 4, 6]), (94, [1, 5, 0, 3, 4, 7]), (11, [1, 0, 3, 4, 6, 7]), (30, [0, 3, 1, 5, 6, 7]), (13, [0, 1, 4, 5, 6, 7]), (94, [2, 5, 0, 3, 4, 6]), (94, [2, 5, 0, 3, 4, 7]), (11, [2, 0, 3, 4, 6, 7]), (30, [0, 3, 2, 5, 6, 7]), (13, [0, 2, 4, 5, 6, 7]), (3, [5, 0, 3, 4, 6, 7]), (94, [3, 4, 1, 2, 5, 6]), (94, [3, 4, 1, 2, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (3, [4, 1, 2, 5, 6, 7]), (13, [1, 3, 5, 4, 6, 7]), (13, [2, 3, 5, 4, 6, 7])]
theorem tagsOK352_6 : checkFootprintTags B352 6 tags352_6 = true := by decide +kernel
theorem labelsOK352_6 : checkTagLabels models6 tags352_6 = true := by decide +kernel


theorem score352_0 : Erdos23Certificate89H8.block0 B352 = (3947430764153479680000000000000) := by decide +kernel


theorem score352_1 : fastTagged1 B352 tags352_4 + 0 = (0) := by decide +kernel


theorem score352_2 : Erdos23Certificate89H8.independentPairScore B352 + (tg3 B352 tags352_6 + 0) = (0) := by decide +kernel


theorem score352_3 : fastTagged4 B352 tags352_4 + 0 = (3902007514619386595971874430720) := by decide +kernel


theorem score352_4 : taggedBlock4 B352 tags352_6 = (1097012880567576408450434112000) := by decide +kernel


theorem score352_5 : Erdos23Certificate89H8.block5 B352 = (-2319670252176076800000000000000) := by decide +kernel


theorem score352_6 : taggedBlock6 B352 tags352_6 = (-30124443008627377806044436480000) := by decide +kernel


theorem score352_7 : taggedBlock7 B352 tags352_6 = (0) := by decide +kernel


theorem score352_8 : fastTagged15 B352 tags352_4 + 0 = (-114425857331454200612309349120) := by decide +kernel


theorem score352_9 : taggedBlock9 B352 tags352_6 = (33124445110641265920000000000000) := by decide +kernel


theorem score352_10 : fastTagged21 B352 tags352_4 + 0 = (4282076042696432128653111720960) := by decide +kernel


theorem score352_11 : taggedBlock11 B352 tags352_6 = (1533924998065152000000000000000) := by decide +kernel


theorem score352_12 : taggedBlock12 B352 tags352_6 = (0) := by decide +kernel


theorem score352_13 : fastTagged29 B352 tags352_3 + 0 = (347301608468374917832491878400) := by decide +kernel


theorem score352_14 : fastTagged30 B352 tags352_4 + 0 = (-16036647671097908618150646927360) := by decide +kernel


theorem score352_15 : fastTagged31 B352 tags352_4 + 0 = (10417951275854689061349566638080) := by decide +kernel


theorem score352_16 : taggedBlock16 B352 tags352_6 = (-977877186266534400000000000000) := by decide +kernel


theorem score352_17 : fastTagged37 B352 tags352_3 + 0 = (-8957297911036948311685235558400) := by decide +kernel


theorem score352_18 : taggedBlock18 B352 tags352_6 = (0) := by decide +kernel


theorem score352_19 : fastTagged43 B352 tags352_4 + 0 = (5962735598177184467972038202880) := by decide +kernel


theorem score352_20 : taggedBlock20 B352 tags352_6 = (-44029595316911339520000000000000) := by decide +kernel


theorem score352_21 : fastTagged48 B352 tags352_3 + 0 = (17531055461656455752692549228800) := by decide +kernel


theorem score352_22 : fastTagged49 B352 tags352_2 + 0 = (-2725296099059243139211305216000) := by decide +kernel


theorem score352_23 : taggedBlock23 B352 tags352_6 = (0) := by decide +kernel


theorem score352_24 : fastTagged51 B352 tags352_2 + 0 = (1074592411470842164932757017600) := by decide +kernel


theorem score352_25 : Erdos23Certificate89H8.block25 B352 = (20187705158209290240000000000000) := by decide +kernel


theorem score352_26 : taggedBlock26 B352 tags352_6 = (0) := by decide +kernel


theorem score352_27 : Erdos23Certificate89H8.compressedBlock27 B352 = (1747539706341623040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked352 : score (Erdos23Enumeration.matrix 8 0x25b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B352 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B352 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B352 x y = Erdos23Certificate89H8Core.B352 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B352 symmetric Erdos23Certificate89H8Core.tags352_2  Erdos23Certificate89H8Core.tags352_3  Erdos23Certificate89H8Core.tags352_4  Erdos23Certificate89H8Core.tags352_6
    Erdos23Certificate89H8Core.tagsOK352_2 Erdos23Certificate89H8Core.labelsOK352_2 Erdos23Certificate89H8Core.tagsOK352_3 Erdos23Certificate89H8Core.labelsOK352_3 Erdos23Certificate89H8Core.tagsOK352_4 Erdos23Certificate89H8Core.labelsOK352_4 Erdos23Certificate89H8Core.tagsOK352_6 Erdos23Certificate89H8Core.labelsOK352_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score352_0, Erdos23Certificate89H8Core.score352_1, Erdos23Certificate89H8Core.score352_2, Erdos23Certificate89H8Core.score352_3, Erdos23Certificate89H8Core.score352_4, Erdos23Certificate89H8Core.score352_5, Erdos23Certificate89H8Core.score352_6, Erdos23Certificate89H8Core.score352_7, Erdos23Certificate89H8Core.score352_8, Erdos23Certificate89H8Core.score352_9, Erdos23Certificate89H8Core.score352_10, Erdos23Certificate89H8Core.score352_11, Erdos23Certificate89H8Core.score352_12, Erdos23Certificate89H8Core.score352_13, Erdos23Certificate89H8Core.score352_14, Erdos23Certificate89H8Core.score352_15, Erdos23Certificate89H8Core.score352_16, Erdos23Certificate89H8Core.score352_17, Erdos23Certificate89H8Core.score352_18, Erdos23Certificate89H8Core.score352_19, Erdos23Certificate89H8Core.score352_20, Erdos23Certificate89H8Core.score352_21, Erdos23Certificate89H8Core.score352_22, Erdos23Certificate89H8Core.score352_23, Erdos23Certificate89H8Core.score352_24, Erdos23Certificate89H8Core.score352_25, Erdos23Certificate89H8Core.score352_26, Erdos23Certificate89H8Core.score352_27]
  decide +kernel

end Erdos23Certificate89H8
