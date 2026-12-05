import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B325 : Matrix 8 := fromRows 8 #[6, 57, 57, 6, 6, 6, 0, 0]

def tags325_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK325_2 : checkFootprintTags B325 2 tags325_2 = true := by decide +kernel
theorem labelsOK325_2 : checkTagLabels models2 tags325_2 = true := by decide +kernel

def tags325_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK325_3 : checkFootprintTags B325 3 tags325_3 = true := by decide +kernel
theorem labelsOK325_3 : checkTagLabels models3 tags325_3 = true := by decide +kernel

def tags325_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK325_4 : checkFootprintTags B325 4 tags325_4 = true := by decide +kernel
theorem labelsOK325_4 : checkTagLabels models4 tags325_4 = true := by decide +kernel

def tags325_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (222, [1, 2, 0, 3, 5, 6]), (222, [1, 2, 0, 3, 5, 7]), (30, [0, 3, 1, 2, 6, 7]), (222, [1, 2, 0, 4, 5, 6]), (222, [1, 2, 0, 4, 5, 7]), (30, [0, 4, 1, 2, 6, 7]), (30, [0, 5, 1, 2, 6, 7]), (75, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (11, [1, 0, 3, 4, 6, 7]), (11, [1, 0, 3, 5, 6, 7]), (11, [1, 0, 4, 5, 6, 7]), (75, [2, 0, 3, 4, 5, 6]), (75, [2, 0, 3, 4, 5, 7]), (11, [2, 0, 3, 4, 6, 7]), (11, [2, 0, 3, 5, 6, 7]), (11, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (222, [1, 2, 3, 4, 5, 6]), (222, [1, 2, 3, 4, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (30, [1, 2, 3, 5, 6, 7]), (30, [1, 2, 4, 5, 6, 7]), (11, [1, 3, 4, 5, 6, 7]), (11, [2, 3, 4, 5, 6, 7])]
theorem tagsOK325_6 : checkFootprintTags B325 6 tags325_6 = true := by decide +kernel
theorem labelsOK325_6 : checkTagLabels models6 tags325_6 = true := by decide +kernel


theorem score325_0 : Erdos23Certificate89H8.block0 B325 = (3947430764153479680000000000000) := by decide +kernel


theorem score325_1 : fastTagged1 B325 tags325_4 + 0 = (0) := by decide +kernel


theorem score325_2 : Erdos23Certificate89H8.independentPairScore B325 + (tg3 B325 tags325_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score325_3 : fastTagged4 B325 tags325_4 + 0 = (15374324914468880126731892040960) := by decide +kernel


theorem score325_4 : taggedBlock4 B325 tags325_6 = (0) := by decide +kernel


theorem score325_5 : Erdos23Certificate89H8.block5 B325 = (-4639340504352153600000000000000) := by decide +kernel


theorem score325_6 : taggedBlock6 B325 tags325_6 = (-31516462889391038069921034240000) := by decide +kernel


theorem score325_7 : taggedBlock7 B325 tags325_6 = (0) := by decide +kernel


theorem score325_8 : fastTagged15 B325 tags325_4 + 0 = (37701261895456337586118541107200) := by decide +kernel


theorem score325_9 : taggedBlock9 B325 tags325_6 = (0) := by decide +kernel


theorem score325_10 : fastTagged21 B325 tags325_4 + 0 = (0) := by decide +kernel


theorem score325_11 : taggedBlock11 B325 tags325_6 = (-47820659645037565440000000000000) := by decide +kernel


theorem score325_12 : taggedBlock12 B325 tags325_6 = (0) := by decide +kernel


theorem score325_13 : fastTagged29 B325 tags325_3 + 0 = (0) := by decide +kernel


theorem score325_14 : fastTagged30 B325 tags325_4 + 0 = (-62330317051942822442086375833600) := by decide +kernel


theorem score325_15 : fastTagged31 B325 tags325_4 + 0 = (-34301160866331898457514892369920) := by decide +kernel


theorem score325_16 : taggedBlock16 B325 tags325_6 = (-9055870576587394560000000000000) := by decide +kernel


theorem score325_17 : fastTagged37 B325 tags325_3 + 0 = (32219324668884103172797326336000) := by decide +kernel


theorem score325_18 : taggedBlock18 B325 tags325_6 = (2613268192494516480000000000000) := by decide +kernel


theorem score325_19 : fastTagged43 B325 tags325_4 + 0 = (28764550340005308631374767247360) := by decide +kernel


theorem score325_20 : taggedBlock20 B325 tags325_6 = (-5214210201968866560000000000000) := by decide +kernel


theorem score325_21 : fastTagged48 B325 tags325_3 + 0 = (28515870922354788575373148224000) := by decide +kernel


theorem score325_22 : fastTagged49 B325 tags325_2 + 0 = (1883427657946766073180251136000) := by decide +kernel


theorem score325_23 : taggedBlock23 B325 tags325_6 = (0) := by decide +kernel


theorem score325_24 : fastTagged51 B325 tags325_2 + 0 = (-498791584319191306869116160000) := by decide +kernel


theorem score325_25 : Erdos23Certificate89H8.block25 B325 = (34805290384158852096000000000000) := by decide +kernel


theorem score325_26 : taggedBlock26 B325 tags325_6 = (0) := by decide +kernel


theorem score325_27 : Erdos23Certificate89H8.compressedBlock27 B325 = (-23593233872982533760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked325 : score (Erdos23Enumeration.matrix 8 0x19b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B325 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B325 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B325 x y = Erdos23Certificate89H8Core.B325 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B325 symmetric Erdos23Certificate89H8Core.tags325_2  Erdos23Certificate89H8Core.tags325_3  Erdos23Certificate89H8Core.tags325_4  Erdos23Certificate89H8Core.tags325_6
    Erdos23Certificate89H8Core.tagsOK325_2 Erdos23Certificate89H8Core.labelsOK325_2 Erdos23Certificate89H8Core.tagsOK325_3 Erdos23Certificate89H8Core.labelsOK325_3 Erdos23Certificate89H8Core.tagsOK325_4 Erdos23Certificate89H8Core.labelsOK325_4 Erdos23Certificate89H8Core.tagsOK325_6 Erdos23Certificate89H8Core.labelsOK325_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score325_0, Erdos23Certificate89H8Core.score325_1, Erdos23Certificate89H8Core.score325_2, Erdos23Certificate89H8Core.score325_3, Erdos23Certificate89H8Core.score325_4, Erdos23Certificate89H8Core.score325_5, Erdos23Certificate89H8Core.score325_6, Erdos23Certificate89H8Core.score325_7, Erdos23Certificate89H8Core.score325_8, Erdos23Certificate89H8Core.score325_9, Erdos23Certificate89H8Core.score325_10, Erdos23Certificate89H8Core.score325_11, Erdos23Certificate89H8Core.score325_12, Erdos23Certificate89H8Core.score325_13, Erdos23Certificate89H8Core.score325_14, Erdos23Certificate89H8Core.score325_15, Erdos23Certificate89H8Core.score325_16, Erdos23Certificate89H8Core.score325_17, Erdos23Certificate89H8Core.score325_18, Erdos23Certificate89H8Core.score325_19, Erdos23Certificate89H8Core.score325_20, Erdos23Certificate89H8Core.score325_21, Erdos23Certificate89H8Core.score325_22, Erdos23Certificate89H8Core.score325_23, Erdos23Certificate89H8Core.score325_24, Erdos23Certificate89H8Core.score325_25, Erdos23Certificate89H8Core.score325_26, Erdos23Certificate89H8Core.score325_27]
  decide +kernel

end Erdos23Certificate89H8
