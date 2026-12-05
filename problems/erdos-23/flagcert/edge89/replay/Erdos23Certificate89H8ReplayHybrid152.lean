import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B152 : Matrix 8 := fromRows 8 #[22, 41, 73, 134, 33, 18, 132, 72]

def tags152_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK152_2 : checkFootprintTags B152 2 tags152_2 = true := by decide +kernel
theorem labelsOK152_2 : checkTagLabels models2 tags152_2 = true := by decide +kernel

def tags152_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [3, 7, 0]), (3, [4, 0, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (3, [5, 1, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (1, [4, 5, 2]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (3, [6, 2, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (3, [7, 3, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK152_3 : checkFootprintTags B152 3 tags152_3 = true := by decide +kernel
theorem labelsOK152_3 : checkTagLabels models3 tags152_3 = true := by decide +kernel

def tags152_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (30, [0, 5, 1, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (12, [0, 6, 7, 1]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (13, [2, 3, 7, 0]), (13, [0, 4, 5, 2]), (13, [0, 2, 6, 4]), (3, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (13, [2, 6, 7, 0]), (3, [4, 0, 5, 3]), (1, [0, 4, 3, 6]), (12, [0, 3, 7, 4]), (0, [0, 3, 5, 6]), (1, [3, 7, 0, 5]), (3, [7, 3, 6, 0]), (3, [4, 0, 5, 6]), (3, [4, 0, 5, 7]), (12, [0, 6, 7, 4]), (1, [6, 7, 0, 5]), (3, [3, 1, 2, 4]), (13, [1, 3, 2, 5]), (13, [2, 3, 1, 6]), (11, [3, 1, 2, 7]), (3, [5, 1, 4, 2]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (3, [6, 2, 7, 1]), (13, [1, 5, 4, 3]), (1, [1, 3, 4, 6]), (3, [3, 1, 7, 4]), (3, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (13, [3, 7, 6, 1]), (3, [5, 1, 4, 6]), (3, [5, 1, 4, 7]), (1, [6, 7, 1, 4]), (12, [1, 6, 7, 5]), (12, [2, 4, 5, 3]), (3, [2, 3, 6, 4]), (3, [3, 2, 7, 4]), (3, [2, 3, 6, 5]), (3, [3, 2, 7, 5]), (30, [2, 7, 3, 6]), (12, [2, 4, 5, 6]), (1, [4, 5, 2, 7]), (3, [6, 2, 7, 4]), (3, [6, 2, 7, 5]), (1, [4, 5, 3, 6]), (12, [3, 4, 5, 7]), (3, [7, 3, 6, 4]), (3, [7, 3, 6, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK152_4 : checkFootprintTags B152 4 tags152_4 = true := by decide +kernel
theorem labelsOK152_4 : checkTagLabels models4 tags152_4 = true := by decide +kernel

def tags152_6 : List (RootTag 8) := [(3448, [0, 3, 5, 1, 4, 2]), (1197, [0, 2, 3, 1, 6, 4]), (1182, [0, 3, 1, 2, 7, 4]), (1182, [1, 2, 0, 3, 6, 5]), (1197, [1, 3, 2, 0, 7, 5]), (3448, [2, 1, 7, 3, 6, 0]), (3298, [0, 5, 2, 6, 1, 4]), (94, [0, 5, 1, 4, 2, 7]), (1110, [0, 6, 2, 7, 1, 4]), (1196, [1, 6, 2, 0, 7, 5]), (94, [1, 4, 0, 5, 3, 6]), (3298, [1, 4, 3, 7, 0, 5]), (1196, [0, 7, 3, 1, 6, 4]), (1110, [1, 7, 3, 6, 0, 5]), (3296, [0, 5, 6, 7, 1, 4]), (1110, [2, 4, 0, 5, 3, 6]), (1196, [3, 4, 0, 2, 5, 7]), (3298, [2, 7, 0, 4, 3, 6]), (94, [2, 7, 3, 6, 0, 5]), (1196, [4, 6, 2, 0, 7, 5]), (1108, [4, 7, 3, 6, 0, 5]), (1196, [2, 5, 1, 3, 4, 6]), (1110, [3, 5, 1, 4, 2, 7]), (94, [3, 6, 2, 7, 1, 4]), (3298, [3, 6, 1, 5, 2, 7]), (1108, [5, 6, 2, 7, 1, 4]), (1196, [5, 7, 3, 1, 6, 4]), (3296, [2, 7, 4, 5, 3, 6])]
theorem tagsOK152_6 : checkFootprintTags B152 6 tags152_6 = true := by decide +kernel
theorem labelsOK152_6 : checkTagLabels models6 tags152_6 = true := by decide +kernel


theorem score152_0 : Erdos23Certificate89H8.block0 B152 = (-21796682915108344320000000000000) := by decide +kernel


theorem score152_1 : fastTagged1 B152 tags152_4 + 0 = (-26422729026979235964273664588800) := by decide +kernel


theorem score152_2 : Erdos23Certificate89H8.independentPairScore B152 + (tg3 B152 tags152_6 + 0) = (0) := by decide +kernel


theorem score152_3 : fastTagged4 B152 tags152_4 + 0 = (-380975688284572087323662263680) := by decide +kernel


theorem score152_4 : taggedBlock4 B152 tags152_6 = (-16069057411069646909578477440000) := by decide +kernel


theorem score152_5 : Erdos23Certificate89H8.block5 B152 = (-171157855651453440000000000000) := by decide +kernel


theorem score152_6 : taggedBlock6 B152 tags152_6 = (56339487540468899809719570432000) := by decide +kernel


theorem score152_7 : taggedBlock7 B152 tags152_6 = (0) := by decide +kernel


theorem score152_8 : fastTagged15 B152 tags152_4 + 0 = (2113811707974933058980840691200) := by decide +kernel


theorem score152_9 : taggedBlock9 B152 tags152_6 = (-13369506368659056000000000000000) := by decide +kernel


theorem score152_10 : fastTagged21 B152 tags152_4 + 0 = (-3217270523527960323627881018880) := by decide +kernel


theorem score152_11 : taggedBlock11 B152 tags152_6 = (55015831735443434137792511232000) := by decide +kernel


theorem score152_12 : taggedBlock12 B152 tags152_6 = (14088171025834913306857928832000) := by decide +kernel


theorem score152_13 : memoGram29 B152 tags152_3 + 0 = (6259118315630919752215789171200) := by decide +kernel


theorem score152_14 : fastTagged30 B152 tags152_4 + 0 = (-6684866501426787209570847267840) := by decide +kernel


theorem score152_15 : fastTagged31 B152 tags152_4 + 0 = (2536593725921149151860174387200) := by decide +kernel


theorem score152_16 : taggedBlock16 B152 tags152_6 = (-389624775656497920000000000000) := by decide +kernel


theorem score152_17 : memoGram37 B152 tags152_3 + 0 = (13652488638515652712928676057600) := by decide +kernel


theorem score152_18 : taggedBlock18 B152 tags152_6 = (-9736041094862100480000000000000) := by decide +kernel


theorem score152_19 : fastTagged43 B152 tags152_4 + 0 = (-11160779928596497779404711040000) := by decide +kernel


theorem score152_20 : taggedBlock20 B152 tags152_6 = (-13916025845329386240000000000000) := by decide +kernel


theorem score152_21 : memoGram48 B152 tags152_3 + 0 = (-594104683282069122381148761600) := by decide +kernel


theorem score152_22 : quadFast49 B152 tags152_2 + 0 = (-1713322404758867455318195584000) := by decide +kernel


theorem score152_23 : taggedBlock23 B152 tags152_6 = (0) := by decide +kernel


theorem score152_24 : memoGram51 B152 tags152_2 + 0 = (-422081040041942778891047808000) := by decide +kernel


theorem score152_25 : Erdos23Certificate89H8.block25 B152 = (-25091365983401507328000000000000) := by decide +kernel


theorem score152_26 : taggedBlock26 B152 tags152_6 = (0) := by decide +kernel


theorem score152_27 : Erdos23Certificate89H8.compressedBlock27 B152 = (1023621021030263040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked152 : score (Erdos23Enumeration.matrix 8 0x9024873) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B152 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B152 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B152 x y = Erdos23Certificate89H8Core.B152 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B152 symmetric Erdos23Certificate89H8Core.tags152_2  Erdos23Certificate89H8Core.tags152_3  Erdos23Certificate89H8Core.tags152_4  Erdos23Certificate89H8Core.tags152_6
    Erdos23Certificate89H8Core.tagsOK152_2 Erdos23Certificate89H8Core.labelsOK152_2 Erdos23Certificate89H8Core.tagsOK152_3 Erdos23Certificate89H8Core.labelsOK152_3 Erdos23Certificate89H8Core.tagsOK152_4 Erdos23Certificate89H8Core.labelsOK152_4 Erdos23Certificate89H8Core.tagsOK152_6 Erdos23Certificate89H8Core.labelsOK152_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score152_0, Erdos23Certificate89H8Core.score152_1, Erdos23Certificate89H8Core.score152_2, Erdos23Certificate89H8Core.score152_3, Erdos23Certificate89H8Core.score152_4, Erdos23Certificate89H8Core.score152_5, Erdos23Certificate89H8Core.score152_6, Erdos23Certificate89H8Core.score152_7, Erdos23Certificate89H8Core.score152_8, Erdos23Certificate89H8Core.score152_9, Erdos23Certificate89H8Core.score152_10, Erdos23Certificate89H8Core.score152_11, Erdos23Certificate89H8Core.score152_12, Erdos23Certificate89H8Core.score152_13, Erdos23Certificate89H8Core.score152_14, Erdos23Certificate89H8Core.score152_15, Erdos23Certificate89H8Core.score152_16, Erdos23Certificate89H8Core.score152_17, Erdos23Certificate89H8Core.score152_18, Erdos23Certificate89H8Core.score152_19, Erdos23Certificate89H8Core.score152_20, Erdos23Certificate89H8Core.score152_21, Erdos23Certificate89H8Core.score152_22, Erdos23Certificate89H8Core.score152_23, Erdos23Certificate89H8Core.score152_24, Erdos23Certificate89H8Core.score152_25, Erdos23Certificate89H8Core.score152_26, Erdos23Certificate89H8Core.score152_27]
  decide +kernel

end Erdos23Certificate89H8

