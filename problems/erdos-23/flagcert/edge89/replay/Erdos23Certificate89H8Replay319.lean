import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B319 : Matrix 8 := fromRows 8 #[6, 121, 25, 6, 6, 130, 2, 32]

def tags319_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK319_2 : checkFootprintTags B319 2 tags319_2 = true := by decide +kernel
theorem labelsOK319_2 : checkTagLabels models2 tags319_2 = true := by decide +kernel

def tags319_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (3, [1, 5, 6]), (3, [5, 1, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK319_3 : checkFootprintTags B319 3 tags319_3 = true := by decide +kernel
theorem labelsOK319_3 : checkTagLabels models3 tags319_3 = true := by decide +kernel

def tags319_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (13, [1, 5, 7, 0]), (3, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (12, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (1, [5, 7, 0, 3]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (1, [5, 7, 0, 4]), (0, [0, 4, 6, 7]), (1, [5, 7, 0, 6]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (13, [1, 3, 2, 6]), (3, [3, 1, 2, 7]), (13, [1, 4, 2, 5]), (13, [1, 4, 2, 6]), (3, [4, 1, 2, 7]), (3, [1, 5, 6, 2]), (3, [5, 1, 7, 2]), (1, [1, 6, 2, 7]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (13, [1, 5, 7, 3]), (3, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (13, [1, 5, 7, 4]), (3, [1, 4, 6, 7]), (13, [1, 5, 7, 6]), (3, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (12, [2, 5, 7, 3]), (1, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (12, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (1, [5, 7, 2, 6]), (0, [3, 4, 5, 6]), (1, [5, 7, 3, 4]), (0, [3, 4, 6, 7]), (1, [5, 7, 3, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK319_4 : checkFootprintTags B319 4 tags319_4 = true := by decide +kernel
theorem labelsOK319_4 : checkTagLabels models4 tags319_4 = true := by decide +kernel

def tags319_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (1246, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (1118, [1, 2, 0, 3, 5, 6]), (3298, [1, 2, 5, 7, 0, 3]), (94, [1, 2, 0, 3, 6, 7]), (1118, [1, 2, 0, 4, 5, 6]), (3298, [1, 2, 5, 7, 0, 4]), (94, [1, 2, 0, 4, 6, 7]), (1187, [1, 0, 5, 7, 2, 6]), (1099, [1, 0, 3, 4, 5, 6]), (1101, [1, 5, 7, 0, 3, 4]), (75, [1, 0, 3, 4, 6, 7]), (1101, [1, 5, 7, 0, 3, 6]), (1101, [1, 5, 7, 0, 4, 6]), (11, [2, 0, 3, 4, 5, 6]), (1100, [2, 5, 7, 0, 3, 4]), (11, [2, 0, 3, 4, 6, 7]), (76, [2, 5, 7, 0, 3, 6]), (76, [2, 5, 7, 0, 4, 6]), (1, [5, 7, 0, 3, 4, 6]), (1118, [1, 2, 3, 4, 5, 6]), (3298, [1, 2, 5, 7, 3, 4]), (94, [1, 2, 3, 4, 6, 7]), (1187, [1, 3, 5, 7, 2, 6]), (1187, [1, 4, 5, 7, 2, 6]), (1101, [1, 5, 7, 3, 4, 6]), (76, [2, 5, 7, 3, 4, 6])]
theorem tagsOK319_6 : checkFootprintTags B319 6 tags319_6 = true := by decide +kernel
theorem labelsOK319_6 : checkTagLabels models6 tags319_6 = true := by decide +kernel


theorem score319_0 : Erdos23Certificate89H8.block0 B319 = (-8924626075477432320000000000000) := by decide +kernel


theorem score319_1 : fastTagged1 B319 tags319_4 + 0 = (7811597041046437536058904043840) := by decide +kernel


theorem score319_2 : Erdos23Certificate89H8.independentPairScore B319 + (tg3 B319 tags319_6 + 0) = (0) := by decide +kernel


theorem score319_3 : fastTagged4 B319 tags319_4 + 0 = (-1795959151016472895039054110720) := by decide +kernel


theorem score319_4 : taggedBlock4 B319 tags319_6 = (0) := by decide +kernel


theorem score319_5 : Erdos23Certificate89H8.block5 B319 = (1204228950330510720000000000000) := by decide +kernel


theorem score319_6 : taggedBlock6 B319 tags319_6 = (13229173178523030541154813856000) := by decide +kernel


theorem score319_7 : taggedBlock7 B319 tags319_6 = (0) := by decide +kernel


theorem score319_8 : fastTagged15 B319 tags319_4 + 0 = (-6673188092102588449143741070080) := by decide +kernel


theorem score319_9 : taggedBlock9 B319 tags319_6 = (0) := by decide +kernel


theorem score319_10 : fastTagged21 B319 tags319_4 + 0 = (9925086587543053000252472448000) := by decide +kernel


theorem score319_11 : taggedBlock11 B319 tags319_6 = (-48097173878195150528707301568000) := by decide +kernel


theorem score319_12 : taggedBlock12 B319 tags319_6 = (0) := by decide +kernel


theorem score319_13 : fastTagged29 B319 tags319_3 + 0 = (-2937837066477964780299063062400) := by decide +kernel


theorem score319_14 : fastTagged30 B319 tags319_4 + 0 = (-6850789674321301137213891321600) := by decide +kernel


theorem score319_15 : fastTagged31 B319 tags319_4 + 0 = (-19268599562260274710882329845760) := by decide +kernel


theorem score319_16 : taggedBlock16 B319 tags319_6 = (23399118429165776974376589120000) := by decide +kernel


theorem score319_17 : fastTagged37 B319 tags319_3 + 0 = (-2970755839547947750160010441600) := by decide +kernel


theorem score319_18 : taggedBlock18 B319 tags319_6 = (-4157988383387250720000000000000) := by decide +kernel


theorem score319_19 : fastTagged43 B319 tags319_4 + 0 = (5503144077764602686798454402560) := by decide +kernel


theorem score319_20 : taggedBlock20 B319 tags319_6 = (21835833220224777600000000000000) := by decide +kernel


theorem score319_21 : fastTagged48 B319 tags319_3 + 0 = (2360378258565090135244283980800) := by decide +kernel


theorem score319_22 : fastTagged49 B319 tags319_2 + 0 = (-1806286062523846623731317152000) := by decide +kernel


theorem score319_23 : taggedBlock23 B319 tags319_6 = (-5467542611088096000000000000000) := by decide +kernel


theorem score319_24 : fastTagged51 B319 tags319_2 + 0 = (-1541836526191400678647556332800) := by decide +kernel


theorem score319_25 : Erdos23Certificate89H8.block25 B319 = (24142367283067934208000000000000) := by decide +kernel


theorem score319_26 : taggedBlock26 B319 tags319_6 = (2897122578616062720000000000000) := by decide +kernel


theorem score319_27 : Erdos23Certificate89H8.compressedBlock27 B319 = (-1931415052410708480000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked319 : score (Erdos23Enumeration.matrix 8 0x40109b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B319 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B319 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B319 x y = Erdos23Certificate89H8Core.B319 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B319 symmetric Erdos23Certificate89H8Core.tags319_2  Erdos23Certificate89H8Core.tags319_3  Erdos23Certificate89H8Core.tags319_4  Erdos23Certificate89H8Core.tags319_6
    Erdos23Certificate89H8Core.tagsOK319_2 Erdos23Certificate89H8Core.labelsOK319_2 Erdos23Certificate89H8Core.tagsOK319_3 Erdos23Certificate89H8Core.labelsOK319_3 Erdos23Certificate89H8Core.tagsOK319_4 Erdos23Certificate89H8Core.labelsOK319_4 Erdos23Certificate89H8Core.tagsOK319_6 Erdos23Certificate89H8Core.labelsOK319_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score319_0, Erdos23Certificate89H8Core.score319_1, Erdos23Certificate89H8Core.score319_2, Erdos23Certificate89H8Core.score319_3, Erdos23Certificate89H8Core.score319_4, Erdos23Certificate89H8Core.score319_5, Erdos23Certificate89H8Core.score319_6, Erdos23Certificate89H8Core.score319_7, Erdos23Certificate89H8Core.score319_8, Erdos23Certificate89H8Core.score319_9, Erdos23Certificate89H8Core.score319_10, Erdos23Certificate89H8Core.score319_11, Erdos23Certificate89H8Core.score319_12, Erdos23Certificate89H8Core.score319_13, Erdos23Certificate89H8Core.score319_14, Erdos23Certificate89H8Core.score319_15, Erdos23Certificate89H8Core.score319_16, Erdos23Certificate89H8Core.score319_17, Erdos23Certificate89H8Core.score319_18, Erdos23Certificate89H8Core.score319_19, Erdos23Certificate89H8Core.score319_20, Erdos23Certificate89H8Core.score319_21, Erdos23Certificate89H8Core.score319_22, Erdos23Certificate89H8Core.score319_23, Erdos23Certificate89H8Core.score319_24, Erdos23Certificate89H8Core.score319_25, Erdos23Certificate89H8Core.score319_26, Erdos23Certificate89H8Core.score319_27]
  decide +kernel

end Erdos23Certificate89H8
