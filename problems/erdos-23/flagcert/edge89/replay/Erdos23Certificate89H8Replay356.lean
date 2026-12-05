import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B356 : Matrix 8 := fromRows 8 #[102, 153, 25, 38, 6, 9, 1, 2]

def tags356_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK356_2 : checkFootprintTags B356 2 tags356_2 = true := by decide +kernel
theorem labelsOK356_2 : checkTagLabels models2 tags356_2 = true := by decide +kernel

def tags356_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]), (3, [1, 4, 7]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK356_3 : checkFootprintTags B356 3 tags356_3 = true := by decide +kernel
theorem labelsOK356_3 : checkTagLabels models3 tags356_3 = true := by decide +kernel

def tags356_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [0, 1, 4, 6]), (11, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 1, 7, 5]), (13, [0, 1, 7, 6]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (3, [5, 0, 3, 7]), (1, [0, 6, 3, 7]), (3, [0, 5, 6, 4]), (1, [0, 5, 4, 7]), (1, [0, 6, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (3, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (1, [1, 7, 2, 6]), (13, [1, 3, 5, 4]), (3, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [1, 3, 5, 7]), (3, [1, 3, 7, 6]), (1, [1, 4, 5, 6]), (3, [1, 4, 7, 5]), (3, [1, 4, 7, 6]), (1, [1, 7, 5, 6]), (13, [2, 3, 5, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 5, 4, 6]), (1, [3, 5, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK356_4 : checkFootprintTags B356 4 tags356_4 = true := by decide +kernel
theorem labelsOK356_4 : checkTagLabels models4 tags356_4 = true := by decide +kernel

def tags356_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (1246, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (3302, [0, 3, 1, 7, 2, 5]), (1197, [0, 1, 3, 2, 7, 6]), (1118, [0, 4, 1, 2, 5, 6]), (1197, [0, 1, 4, 2, 7, 5]), (1197, [0, 1, 4, 2, 7, 6]), (1101, [0, 1, 7, 2, 5, 6]), (1197, [0, 1, 3, 5, 4, 6]), (1118, [1, 5, 0, 3, 4, 7]), (1101, [1, 0, 6, 3, 4, 7]), (1197, [0, 1, 3, 5, 7, 6]), (1109, [0, 1, 4, 7, 5, 6]), (1197, [0, 2, 3, 5, 4, 6]), (94, [2, 5, 0, 3, 4, 7]), (77, [2, 0, 6, 3, 4, 7]), (94, [0, 3, 2, 5, 6, 7]), (77, [0, 2, 4, 5, 6, 7]), (13, [0, 5, 3, 6, 4, 7]), (94, [3, 4, 1, 2, 5, 6]), (1197, [1, 3, 2, 4, 5, 7]), (94, [1, 2, 3, 4, 7, 6]), (77, [3, 1, 7, 2, 5, 6]), (13, [1, 4, 2, 7, 5, 6]), (77, [1, 3, 5, 4, 7, 6]), (13, [2, 3, 5, 4, 6, 7])]
theorem tagsOK356_6 : checkFootprintTags B356 6 tags356_6 = true := by decide +kernel
theorem labelsOK356_6 : checkTagLabels models6 tags356_6 = true := by decide +kernel


theorem score356_0 : Erdos23Certificate89H8.block0 B356 = (-21796682915108344320000000000000) := by decide +kernel


theorem score356_1 : fastTagged1 B356 tags356_4 + 0 = (0) := by decide +kernel


theorem score356_2 : Erdos23Certificate89H8.independentPairScore B356 + (tg3 B356 tags356_6 + 0) = (0) := by decide +kernel


theorem score356_3 : fastTagged4 B356 tags356_4 + 0 = (-181706369944606889332324872960) := by decide +kernel


theorem score356_4 : taggedBlock4 B356 tags356_6 = (-16497431376284669283695952576000) := by decide +kernel


theorem score356_5 : Erdos23Certificate89H8.block5 B356 = (-1482898513435637760000000000000) := by decide +kernel


theorem score356_6 : taggedBlock6 B356 tags356_6 = (0) := by decide +kernel


theorem score356_7 : taggedBlock7 B356 tags356_6 = (0) := by decide +kernel


theorem score356_8 : fastTagged15 B356 tags356_4 + 0 = (-15720676885471691333485858003200) := by decide +kernel


theorem score356_9 : taggedBlock9 B356 tags356_6 = (70862140304908666560000000000000) := by decide +kernel


theorem score356_10 : fastTagged21 B356 tags356_4 + 0 = (10099735331051524355220672633600) := by decide +kernel


theorem score356_11 : taggedBlock11 B356 tags356_6 = (-2165886444972096000000000000000) := by decide +kernel


theorem score356_12 : taggedBlock12 B356 tags356_6 = (-17205003651767500800000000000000) := by decide +kernel


theorem score356_13 : fastTagged29 B356 tags356_3 + 0 = (-2924308763604308418197570726400) := by decide +kernel


theorem score356_14 : fastTagged30 B356 tags356_4 + 0 = (6338632682474898312450378758400) := by decide +kernel


theorem score356_15 : fastTagged31 B356 tags356_4 + 0 = (-7411314396466228568891801852160) := by decide +kernel


theorem score356_16 : taggedBlock16 B356 tags356_6 = (0) := by decide +kernel


theorem score356_17 : fastTagged37 B356 tags356_3 + 0 = (-11593175368417467788256999552000) := by decide +kernel


theorem score356_18 : taggedBlock18 B356 tags356_6 = (0) := by decide +kernel


theorem score356_19 : fastTagged43 B356 tags356_4 + 0 = (-929469698925580434960678574080) := by decide +kernel


theorem score356_20 : taggedBlock20 B356 tags356_6 = (28051457748417734400000000000000) := by decide +kernel


theorem score356_21 : fastTagged48 B356 tags356_3 + 0 = (-5540475203952048083707038316800) := by decide +kernel


theorem score356_22 : fastTagged49 B356 tags356_2 + 0 = (-1279103954939839976354136576000) := by decide +kernel


theorem score356_23 : taggedBlock23 B356 tags356_6 = (-2259917612583079680000000000000) := by decide +kernel


theorem score356_24 : fastTagged51 B356 tags356_2 + 0 = (-1142331164755390596028207334400) := by decide +kernel


theorem score356_25 : Erdos23Certificate89H8.block25 B356 = (-5451788575266130944000000000000) := by decide +kernel


theorem score356_26 : taggedBlock26 B356 tags356_6 = (0) := by decide +kernel


theorem score356_27 : Erdos23Certificate89H8.compressedBlock27 B356 = (-1910421410536679040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked356 : score (Erdos23Enumeration.matrix 8 0x40a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B356 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B356 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B356 x y = Erdos23Certificate89H8Core.B356 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B356 symmetric Erdos23Certificate89H8Core.tags356_2  Erdos23Certificate89H8Core.tags356_3  Erdos23Certificate89H8Core.tags356_4  Erdos23Certificate89H8Core.tags356_6
    Erdos23Certificate89H8Core.tagsOK356_2 Erdos23Certificate89H8Core.labelsOK356_2 Erdos23Certificate89H8Core.tagsOK356_3 Erdos23Certificate89H8Core.labelsOK356_3 Erdos23Certificate89H8Core.tagsOK356_4 Erdos23Certificate89H8Core.labelsOK356_4 Erdos23Certificate89H8Core.tagsOK356_6 Erdos23Certificate89H8Core.labelsOK356_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score356_0, Erdos23Certificate89H8Core.score356_1, Erdos23Certificate89H8Core.score356_2, Erdos23Certificate89H8Core.score356_3, Erdos23Certificate89H8Core.score356_4, Erdos23Certificate89H8Core.score356_5, Erdos23Certificate89H8Core.score356_6, Erdos23Certificate89H8Core.score356_7, Erdos23Certificate89H8Core.score356_8, Erdos23Certificate89H8Core.score356_9, Erdos23Certificate89H8Core.score356_10, Erdos23Certificate89H8Core.score356_11, Erdos23Certificate89H8Core.score356_12, Erdos23Certificate89H8Core.score356_13, Erdos23Certificate89H8Core.score356_14, Erdos23Certificate89H8Core.score356_15, Erdos23Certificate89H8Core.score356_16, Erdos23Certificate89H8Core.score356_17, Erdos23Certificate89H8Core.score356_18, Erdos23Certificate89H8Core.score356_19, Erdos23Certificate89H8Core.score356_20, Erdos23Certificate89H8Core.score356_21, Erdos23Certificate89H8Core.score356_22, Erdos23Certificate89H8Core.score356_23, Erdos23Certificate89H8Core.score356_24, Erdos23Certificate89H8Core.score356_25, Erdos23Certificate89H8Core.score356_26, Erdos23Certificate89H8Core.score356_27]
  decide +kernel

end Erdos23Certificate89H8
