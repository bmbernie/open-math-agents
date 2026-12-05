import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B329 : Matrix 8 := fromRows 8 #[70, 185, 57, 6, 6, 6, 1, 2]

def tags329_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK329_2 : checkFootprintTags B329 2 tags329_2 = true := by decide +kernel
theorem labelsOK329_2 : checkTagLabels models2 tags329_2 = true := by decide +kernel

def tags329_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (3, [1, 4, 7]), (1, [1, 5, 6]), (3, [1, 5, 7]), (1, [1, 7, 6]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK329_3 : checkFootprintTags B329 3 tags329_3 = true := by decide +kernel
theorem labelsOK329_3 : checkTagLabels models3 tags329_3 = true := by decide +kernel

def tags329_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (11, [1, 0, 4, 7]), (13, [0, 1, 5, 6]), (11, [1, 0, 5, 7]), (13, [0, 1, 7, 6]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (1, [0, 6, 3, 5]), (0, [0, 3, 5, 7]), (1, [0, 6, 3, 7]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (3, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (3, [5, 1, 2, 6]), (13, [1, 5, 2, 7]), (1, [1, 7, 2, 6]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (11, [1, 3, 5, 7]), (3, [1, 3, 7, 6]), (3, [1, 4, 5, 6]), (11, [1, 4, 5, 7]), (3, [1, 4, 7, 6]), (3, [1, 5, 7, 6]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK329_4 : checkFootprintTags B329 4 tags329_4 = true := by decide +kernel
theorem labelsOK329_4 : checkTagLabels models4 tags329_4 = true := by decide +kernel

def tags329_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3302, [1, 2, 0, 6, 3, 4]), (1246, [1, 2, 0, 3, 4, 7]), (3302, [1, 2, 0, 6, 3, 5]), (1246, [1, 2, 0, 3, 5, 7]), (1197, [0, 1, 3, 2, 7, 6]), (3302, [1, 2, 0, 6, 4, 5]), (1246, [1, 2, 0, 4, 5, 7]), (1197, [0, 1, 4, 2, 7, 6]), (1197, [0, 1, 5, 2, 7, 6]), (1101, [1, 0, 6, 3, 4, 5]), (1099, [1, 0, 3, 4, 5, 7]), (1101, [1, 0, 6, 3, 4, 7]), (1101, [1, 0, 6, 3, 5, 7]), (1101, [1, 0, 6, 4, 5, 7]), (1101, [2, 0, 6, 3, 4, 5]), (75, [2, 0, 3, 4, 5, 7]), (77, [2, 0, 6, 3, 4, 7]), (77, [2, 0, 6, 3, 5, 7]), (77, [2, 0, 6, 4, 5, 7]), (1, [0, 6, 3, 4, 5, 7]), (222, [1, 2, 3, 4, 5, 6]), (1246, [1, 2, 3, 4, 5, 7]), (94, [1, 2, 3, 4, 7, 6]), (94, [1, 2, 3, 5, 7, 6]), (94, [1, 2, 4, 5, 7, 6]), (75, [1, 3, 4, 5, 7, 6]), (11, [2, 3, 4, 5, 6, 7])]
theorem tagsOK329_6 : checkFootprintTags B329 6 tags329_6 = true := by decide +kernel
theorem labelsOK329_6 : checkTagLabels models6 tags329_6 = true := by decide +kernel


theorem score329_0 : Erdos23Certificate89H8.block0 B329 = (-21796682915108344320000000000000) := by decide +kernel


theorem score329_1 : fastTagged1 B329 tags329_4 + 0 = (0) := by decide +kernel


theorem score329_2 : Erdos23Certificate89H8.independentPairScore B329 + (tg3 B329 tags329_6 + 0) = (0) := by decide +kernel


theorem score329_3 : fastTagged4 B329 tags329_4 + 0 = (-1301529025674463207055035694400) := by decide +kernel


theorem score329_4 : taggedBlock4 B329 tags329_6 = (0) := by decide +kernel


theorem score329_5 : Erdos23Certificate89H8.block5 B329 = (-1680978318032724480000000000000) := by decide +kernel


theorem score329_6 : taggedBlock6 B329 tags329_6 = (-842450087369658985603160544000) := by decide +kernel


theorem score329_7 : taggedBlock7 B329 tags329_6 = (0) := by decide +kernel


theorem score329_8 : fastTagged15 B329 tags329_4 + 0 = (4561970866304132183275289347200) := by decide +kernel


theorem score329_9 : taggedBlock9 B329 tags329_6 = (-18553722858612184320000000000000) := by decide +kernel


theorem score329_10 : fastTagged21 B329 tags329_4 + 0 = (-3398010795150824922037576312320) := by decide +kernel


theorem score329_11 : taggedBlock11 B329 tags329_6 = (-24997733949335938560000000000000) := by decide +kernel


theorem score329_12 : taggedBlock12 B329 tags329_6 = (-30760782124305119040000000000000) := by decide +kernel


theorem score329_13 : fastTagged29 B329 tags329_3 + 0 = (3094049038754933953565136249600) := by decide +kernel


theorem score329_14 : fastTagged30 B329 tags329_4 + 0 = (6743857892766550871465857512960) := by decide +kernel


theorem score329_15 : fastTagged31 B329 tags329_4 + 0 = (14487471364247860193972925759360) := by decide +kernel


theorem score329_16 : taggedBlock16 B329 tags329_6 = (0) := by decide +kernel


theorem score329_17 : fastTagged37 B329 tags329_3 + 0 = (1554197942705170111376213894400) := by decide +kernel


theorem score329_18 : taggedBlock18 B329 tags329_6 = (-1205412655207844160000000000000) := by decide +kernel


theorem score329_19 : fastTagged43 B329 tags329_4 + 0 = (10316400109119359485538442140160) := by decide +kernel


theorem score329_20 : taggedBlock20 B329 tags329_6 = (58386605033814583680000000000000) := by decide +kernel


theorem score329_21 : fastTagged48 B329 tags329_3 + 0 = (-26833839791625253575284342400) := by decide +kernel


theorem score329_22 : fastTagged49 B329 tags329_2 + 0 = (962275929391687623868907136000) := by decide +kernel


theorem score329_23 : taggedBlock23 B329 tags329_6 = (0) := by decide +kernel


theorem score329_24 : fastTagged51 B329 tags329_2 + 0 = (-400511999692649744788859308800) := by decide +kernel


theorem score329_25 : Erdos23Certificate89H8.block25 B329 = (9700553426985945216000000000000) := by decide +kernel


theorem score329_26 : taggedBlock26 B329 tags329_6 = (2298803785206223680000000000000) := by decide +kernel


theorem score329_27 : Erdos23Certificate89H8.compressedBlock27 B329 = (-7259818535644973760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked329 : score (Erdos23Enumeration.matrix 8 0x4099b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B329 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B329 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B329 x y = Erdos23Certificate89H8Core.B329 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B329 symmetric Erdos23Certificate89H8Core.tags329_2  Erdos23Certificate89H8Core.tags329_3  Erdos23Certificate89H8Core.tags329_4  Erdos23Certificate89H8Core.tags329_6
    Erdos23Certificate89H8Core.tagsOK329_2 Erdos23Certificate89H8Core.labelsOK329_2 Erdos23Certificate89H8Core.tagsOK329_3 Erdos23Certificate89H8Core.labelsOK329_3 Erdos23Certificate89H8Core.tagsOK329_4 Erdos23Certificate89H8Core.labelsOK329_4 Erdos23Certificate89H8Core.tagsOK329_6 Erdos23Certificate89H8Core.labelsOK329_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score329_0, Erdos23Certificate89H8Core.score329_1, Erdos23Certificate89H8Core.score329_2, Erdos23Certificate89H8Core.score329_3, Erdos23Certificate89H8Core.score329_4, Erdos23Certificate89H8Core.score329_5, Erdos23Certificate89H8Core.score329_6, Erdos23Certificate89H8Core.score329_7, Erdos23Certificate89H8Core.score329_8, Erdos23Certificate89H8Core.score329_9, Erdos23Certificate89H8Core.score329_10, Erdos23Certificate89H8Core.score329_11, Erdos23Certificate89H8Core.score329_12, Erdos23Certificate89H8Core.score329_13, Erdos23Certificate89H8Core.score329_14, Erdos23Certificate89H8Core.score329_15, Erdos23Certificate89H8Core.score329_16, Erdos23Certificate89H8Core.score329_17, Erdos23Certificate89H8Core.score329_18, Erdos23Certificate89H8Core.score329_19, Erdos23Certificate89H8Core.score329_20, Erdos23Certificate89H8Core.score329_21, Erdos23Certificate89H8Core.score329_22, Erdos23Certificate89H8Core.score329_23, Erdos23Certificate89H8Core.score329_24, Erdos23Certificate89H8Core.score329_25, Erdos23Certificate89H8Core.score329_26, Erdos23Certificate89H8Core.score329_27]
  decide +kernel

end Erdos23Certificate89H8
