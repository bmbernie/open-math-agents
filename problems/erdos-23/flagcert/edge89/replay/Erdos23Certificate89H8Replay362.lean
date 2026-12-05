import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B362 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 198, 9, 16, 16]

def tags362_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK362_2 : checkFootprintTags B362 2 tags362_2 = true := by decide +kernel
theorem labelsOK362_2 : checkTagLabels models2 tags362_2 = true := by decide +kernel

def tags362_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [4, 6, 0]), (1, [4, 7, 0]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (3, [4, 1, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (3, [4, 2, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (1, [4, 7, 3]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (1, [4, 7, 5]), (3, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK362_3 : checkFootprintTags B362 3 tags362_3 = true := by decide +kernel
theorem labelsOK362_3 : checkTagLabels models3 tags362_3 = true := by decide +kernel

def tags362_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [1, 4, 6, 0]), (13, [1, 4, 7, 0]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [2, 4, 6, 0]), (13, [2, 4, 7, 0]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (1, [4, 6, 0, 3]), (1, [4, 7, 0, 3]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (12, [0, 4, 6, 5]), (12, [0, 4, 7, 5]), (3, [4, 6, 7, 0]), (1, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (13, [1, 4, 7, 3]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (3, [4, 1, 6, 5]), (3, [4, 1, 7, 5]), (11, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (13, [2, 4, 7, 3]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (3, [4, 2, 6, 5]), (3, [4, 2, 7, 5]), (11, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (12, [3, 4, 6, 5]), (12, [3, 4, 7, 5]), (3, [4, 6, 7, 3]), (1, [3, 5, 6, 7]), (3, [4, 6, 7, 5])]
theorem tagsOK362_4 : checkFootprintTags B362 4 tags362_4 = true := by decide +kernel
theorem labelsOK362_4 : checkTagLabels models4 tags362_4 = true := by decide +kernel

def tags362_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 4, 6, 0, 3]), (3302, [1, 2, 4, 7, 0, 3]), (222, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (30, [0, 3, 1, 2, 6, 7]), (1182, [0, 4, 1, 2, 6, 5]), (1182, [0, 4, 1, 2, 7, 5]), (1118, [4, 0, 1, 2, 6, 7]), (11, [0, 1, 2, 5, 6, 7]), (3298, [1, 5, 4, 6, 0, 3]), (3298, [1, 5, 4, 7, 0, 3]), (1109, [1, 4, 6, 7, 0, 3]), (30, [0, 3, 1, 5, 6, 7]), (1110, [4, 0, 1, 5, 6, 7]), (3298, [2, 5, 4, 6, 0, 3]), (3298, [2, 5, 4, 7, 0, 3]), (1109, [2, 4, 6, 7, 0, 3]), (30, [0, 3, 2, 5, 6, 7]), (1110, [4, 0, 2, 5, 6, 7]), (1108, [4, 5, 0, 3, 6, 7]), (1182, [3, 4, 1, 2, 6, 5]), (1182, [3, 4, 1, 2, 7, 5]), (1118, [4, 3, 1, 2, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (75, [4, 1, 2, 6, 7, 5]), (1110, [4, 3, 1, 5, 6, 7]), (1110, [4, 3, 2, 5, 6, 7])]
theorem tagsOK362_6 : checkFootprintTags B362 6 tags362_6 = true := by decide +kernel
theorem labelsOK362_6 : checkTagLabels models6 tags362_6 = true := by decide +kernel


theorem score362_0 : Erdos23Certificate89H8.block0 B362 = (-21796682915108344320000000000000) := by decide +kernel


theorem score362_1 : fastTagged1 B362 tags362_4 + 0 = (10517112168432179761385527380480) := by decide +kernel


theorem score362_2 : Erdos23Certificate89H8.independentPairScore B362 + (tg3 B362 tags362_6 + 0) = (0) := by decide +kernel


theorem score362_3 : fastTagged4 B362 tags362_4 + 0 = (-88778184099715685705332836480) := by decide +kernel


theorem score362_4 : taggedBlock4 B362 tags362_6 = (2191183056005591883249641088000) := by decide +kernel


theorem score362_5 : Erdos23Certificate89H8.block5 B362 = (437872977764006400000000000000) := by decide +kernel


theorem score362_6 : taggedBlock6 B362 tags362_6 = (628463836203559321815843840000) := by decide +kernel


theorem score362_7 : taggedBlock7 B362 tags362_6 = (0) := by decide +kernel


theorem score362_8 : fastTagged15 B362 tags362_4 + 0 = (5264821028322846829100144171520) := by decide +kernel


theorem score362_9 : taggedBlock9 B362 tags362_6 = (-19891935461834916480000000000000) := by decide +kernel


theorem score362_10 : fastTagged21 B362 tags362_4 + 0 = (2009718831501265515319812372480) := by decide +kernel


theorem score362_11 : taggedBlock11 B362 tags362_6 = (3768778029403863445055708160000) := by decide +kernel


theorem score362_12 : taggedBlock12 B362 tags362_6 = (-22267014841492122240000000000000) := by decide +kernel


theorem score362_13 : fastTagged29 B362 tags362_3 + 0 = (8811534615494094972422073216000) := by decide +kernel


theorem score362_14 : fastTagged30 B362 tags362_4 + 0 = (-8616213440783487233311824345600) := by decide +kernel


theorem score362_15 : fastTagged31 B362 tags362_4 + 0 = (5945264156157825187075133429760) := by decide +kernel


theorem score362_16 : taggedBlock16 B362 tags362_6 = (1739371164419528640000000000000) := by decide +kernel


theorem score362_17 : fastTagged37 B362 tags362_3 + 0 = (-2691278306162112005158668710400) := by decide +kernel


theorem score362_18 : taggedBlock18 B362 tags362_6 = (43922298828526272000000000000000) := by decide +kernel


theorem score362_19 : fastTagged43 B362 tags362_4 + 0 = (3502785689290684454541674757120) := by decide +kernel


theorem score362_20 : taggedBlock20 B362 tags362_6 = (0) := by decide +kernel


theorem score362_21 : fastTagged48 B362 tags362_3 + 0 = (-20239756961542607116581827596800) := by decide +kernel


theorem score362_22 : fastTagged49 B362 tags362_2 + 0 = (2104675904600949480675336000000) := by decide +kernel


theorem score362_23 : taggedBlock23 B362 tags362_6 = (22672076693978638080000000000000) := by decide +kernel


theorem score362_24 : fastTagged51 B362 tags362_2 + 0 = (2010545401444859664076870886400) := by decide +kernel


theorem score362_25 : Erdos23Certificate89H8.block25 B362 = (-18358757860898923776000000000000) := by decide +kernel


theorem score362_26 : taggedBlock26 B362 tags362_6 = (0) := by decide +kernel


theorem score362_27 : Erdos23Certificate89H8.compressedBlock27 B362 = (-1700846951139040320000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked362 : score (Erdos23Enumeration.matrix 8 0x20825b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B362 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B362 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B362 x y = Erdos23Certificate89H8Core.B362 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B362 symmetric Erdos23Certificate89H8Core.tags362_2  Erdos23Certificate89H8Core.tags362_3  Erdos23Certificate89H8Core.tags362_4  Erdos23Certificate89H8Core.tags362_6
    Erdos23Certificate89H8Core.tagsOK362_2 Erdos23Certificate89H8Core.labelsOK362_2 Erdos23Certificate89H8Core.tagsOK362_3 Erdos23Certificate89H8Core.labelsOK362_3 Erdos23Certificate89H8Core.tagsOK362_4 Erdos23Certificate89H8Core.labelsOK362_4 Erdos23Certificate89H8Core.tagsOK362_6 Erdos23Certificate89H8Core.labelsOK362_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score362_0, Erdos23Certificate89H8Core.score362_1, Erdos23Certificate89H8Core.score362_2, Erdos23Certificate89H8Core.score362_3, Erdos23Certificate89H8Core.score362_4, Erdos23Certificate89H8Core.score362_5, Erdos23Certificate89H8Core.score362_6, Erdos23Certificate89H8Core.score362_7, Erdos23Certificate89H8Core.score362_8, Erdos23Certificate89H8Core.score362_9, Erdos23Certificate89H8Core.score362_10, Erdos23Certificate89H8Core.score362_11, Erdos23Certificate89H8Core.score362_12, Erdos23Certificate89H8Core.score362_13, Erdos23Certificate89H8Core.score362_14, Erdos23Certificate89H8Core.score362_15, Erdos23Certificate89H8Core.score362_16, Erdos23Certificate89H8Core.score362_17, Erdos23Certificate89H8Core.score362_18, Erdos23Certificate89H8Core.score362_19, Erdos23Certificate89H8Core.score362_20, Erdos23Certificate89H8Core.score362_21, Erdos23Certificate89H8Core.score362_22, Erdos23Certificate89H8Core.score362_23, Erdos23Certificate89H8Core.score362_24, Erdos23Certificate89H8Core.score362_25, Erdos23Certificate89H8Core.score362_26, Erdos23Certificate89H8Core.score362_27]
  decide +kernel

end Erdos23Certificate89H8
