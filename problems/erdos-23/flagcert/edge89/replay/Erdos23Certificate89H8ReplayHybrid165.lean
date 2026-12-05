import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B165 : Matrix 8 := fromRows 8 #[6, 105, 241, 146, 12, 6, 6, 12]

def tags165_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK165_2 : checkFootprintTags B165 2 tags165_2 = true := by decide +kernel
theorem labelsOK165_2 : checkTagLabels models2 tags165_2 = true := by decide +kernel

def tags165_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [3, 7, 0]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (3, [6, 1, 2]), (1, [2, 7, 1]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [2, 6, 3]), (3, [7, 2, 3]), (3, [2, 4, 5]), (3, [2, 4, 6]), (3, [2, 4, 7]), (3, [2, 5, 6]), (3, [2, 5, 7]), (3, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [3, 4, 7]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK165_3 : checkFootprintTags B165 3 tags165_3 = true := by decide +kernel
theorem labelsOK165_3 : checkTagLabels models3 tags165_3 = true := by decide +kernel

def tags165_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (13, [0, 2, 7, 1]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [2, 0, 6, 3]), (13, [2, 7, 3, 0]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (11, [2, 0, 5, 7]), (11, [2, 0, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (3, [3, 4, 7, 0]), (0, [0, 3, 5, 6]), (1, [3, 7, 0, 5]), (1, [3, 7, 0, 6]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [1, 6, 2, 3]), (13, [3, 7, 2, 1]), (13, [2, 5, 1, 4]), (13, [2, 6, 1, 4]), (3, [2, 4, 7, 1]), (30, [1, 2, 5, 6]), (13, [2, 5, 1, 7]), (13, [2, 6, 1, 7]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (11, [3, 1, 4, 7]), (11, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (13, [1, 3, 7, 6]), (3, [1, 5, 6, 4]), (1, [1, 5, 4, 7]), (1, [1, 6, 4, 7]), (3, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (13, [2, 4, 3, 6]), (30, [2, 3, 4, 7]), (3, [2, 5, 6, 3]), (13, [2, 7, 3, 5]), (13, [2, 7, 3, 6]), (11, [2, 4, 5, 6]), (11, [2, 4, 5, 7]), (11, [2, 4, 6, 7]), (11, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (3, [3, 4, 7, 5]), (3, [3, 4, 7, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK165_4 : checkFootprintTags B165 4 tags165_4 = true := by decide +kernel
theorem labelsOK165_4 : checkTagLabels models4 tags165_4 = true := by decide +kernel

def tags165_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [1, 2, 4, 3, 0, 6]), (3308, [2, 3, 1, 0, 4, 7]), (1246, [1, 2, 0, 5, 6, 3]), (3308, [1, 2, 7, 3, 0, 5]), (3308, [1, 2, 7, 3, 0, 6]), (1246, [2, 1, 0, 5, 6, 4]), (1118, [2, 1, 0, 5, 4, 7]), (1118, [2, 1, 0, 6, 4, 7]), (1246, [2, 1, 0, 5, 6, 7]), (1101, [1, 3, 4, 0, 5, 6]), (1109, [1, 3, 4, 7, 0, 5]), (1109, [1, 3, 4, 7, 0, 6]), (1101, [1, 3, 7, 0, 5, 6]), (11, [1, 0, 5, 6, 4, 7]), (1101, [2, 4, 3, 0, 5, 6]), (1118, [2, 3, 4, 7, 0, 5]), (1118, [2, 3, 4, 7, 0, 6]), (1101, [2, 7, 3, 0, 5, 6]), (1099, [2, 0, 4, 5, 6, 7]), (3, [3, 4, 7, 0, 5, 6]), (3308, [1, 2, 4, 3, 5, 6]), (3308, [2, 3, 1, 5, 4, 7]), (3308, [2, 3, 1, 6, 4, 7]), (3308, [1, 2, 7, 3, 5, 6]), (1118, [2, 1, 5, 6, 4, 7]), (1109, [1, 3, 4, 7, 5, 6]), (1118, [2, 3, 4, 7, 5, 6])]
theorem tagsOK165_6 : checkFootprintTags B165 6 tags165_6 = true := by decide +kernel
theorem labelsOK165_6 : checkTagLabels models6 tags165_6 = true := by decide +kernel


theorem score165_0 : Erdos23Certificate89H8.block0 B165 = (-34668739754739256320000000000000) := by decide +kernel


theorem score165_1 : fastTagged1 B165 tags165_4 + 0 = (0) := by decide +kernel


theorem score165_2 : Erdos23Certificate89H8.independentPairScore B165 + (tg3 B165 tags165_6 + 0) = (0) := by decide +kernel


theorem score165_3 : fastTagged4 B165 tags165_4 + 0 = (-2170499985630829047926599102080) := by decide +kernel


theorem score165_4 : taggedBlock4 B165 tags165_6 = (0) := by decide +kernel


theorem score165_5 : Erdos23Certificate89H8.block5 B165 = (2108696868832498560000000000000) := by decide +kernel


theorem score165_6 : taggedBlock6 B165 tags165_6 = (-51332653319976262080000000000000) := by decide +kernel


theorem score165_7 : taggedBlock7 B165 tags165_6 = (0) := by decide +kernel


theorem score165_8 : fastTagged15 B165 tags165_4 + 0 = (-47786768322369984008479903472640) := by decide +kernel


theorem score165_9 : taggedBlock9 B165 tags165_6 = (112677953151398120640000000000000) := by decide +kernel


theorem score165_10 : fastTagged21 B165 tags165_4 + 0 = (5478392383391121225578188266240) := by decide +kernel


theorem score165_11 : taggedBlock11 B165 tags165_6 = (9038203047591822720000000000000) := by decide +kernel


theorem score165_12 : taggedBlock12 B165 tags165_6 = (0) := by decide +kernel


theorem score165_13 : memoGram29 B165 tags165_3 + 0 = (-13894717902591753644270643820800) := by decide +kernel


theorem score165_14 : fastTagged30 B165 tags165_4 + 0 = (6178879588552771827367686608640) := by decide +kernel


theorem score165_15 : fastTagged31 B165 tags165_4 + 0 = (-35372245232874298595528290371840) := by decide +kernel


theorem score165_16 : taggedBlock16 B165 tags165_6 = (0) := by decide +kernel


theorem score165_17 : memoGram37 B165 tags165_3 + 0 = (-13428896515622158589423684294400) := by decide +kernel


theorem score165_18 : taggedBlock18 B165 tags165_6 = (0) := by decide +kernel


theorem score165_19 : fastTagged43 B165 tags165_4 + 0 = (-932894020594777387545564802560) := by decide +kernel


theorem score165_20 : taggedBlock20 B165 tags165_6 = (15129039646732999680000000000000) := by decide +kernel


theorem score165_21 : memoGram48 B165 tags165_3 + 0 = (5586261883998166169227718150400) := by decide +kernel


theorem score165_22 : quadFast49 B165 tags165_2 + 0 = (-1070495300006270561007002880000) := by decide +kernel


theorem score165_23 : taggedBlock23 B165 tags165_6 = (30618238622093337600000000000000) := by decide +kernel


theorem score165_24 : memoGram51 B165 tags165_2 + 0 = (106855916335731253774236384000) := by decide +kernel


theorem score165_25 : Erdos23Certificate89H8.block25 B165 = (6246803901623015808000000000000) := by decide +kernel


theorem score165_26 : taggedBlock26 B165 tags165_6 = (-8470934496170879040000000000000) := by decide +kernel


theorem score165_27 : Erdos23Certificate89H8.compressedBlock27 B165 = (15853085506948536000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked165 : score (Erdos23Enumeration.matrix 8 0x1831b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B165 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B165 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B165 x y = Erdos23Certificate89H8Core.B165 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B165 symmetric Erdos23Certificate89H8Core.tags165_2  Erdos23Certificate89H8Core.tags165_3  Erdos23Certificate89H8Core.tags165_4  Erdos23Certificate89H8Core.tags165_6
    Erdos23Certificate89H8Core.tagsOK165_2 Erdos23Certificate89H8Core.labelsOK165_2 Erdos23Certificate89H8Core.tagsOK165_3 Erdos23Certificate89H8Core.labelsOK165_3 Erdos23Certificate89H8Core.tagsOK165_4 Erdos23Certificate89H8Core.labelsOK165_4 Erdos23Certificate89H8Core.tagsOK165_6 Erdos23Certificate89H8Core.labelsOK165_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score165_0, Erdos23Certificate89H8Core.score165_1, Erdos23Certificate89H8Core.score165_2, Erdos23Certificate89H8Core.score165_3, Erdos23Certificate89H8Core.score165_4, Erdos23Certificate89H8Core.score165_5, Erdos23Certificate89H8Core.score165_6, Erdos23Certificate89H8Core.score165_7, Erdos23Certificate89H8Core.score165_8, Erdos23Certificate89H8Core.score165_9, Erdos23Certificate89H8Core.score165_10, Erdos23Certificate89H8Core.score165_11, Erdos23Certificate89H8Core.score165_12, Erdos23Certificate89H8Core.score165_13, Erdos23Certificate89H8Core.score165_14, Erdos23Certificate89H8Core.score165_15, Erdos23Certificate89H8Core.score165_16, Erdos23Certificate89H8Core.score165_17, Erdos23Certificate89H8Core.score165_18, Erdos23Certificate89H8Core.score165_19, Erdos23Certificate89H8Core.score165_20, Erdos23Certificate89H8Core.score165_21, Erdos23Certificate89H8Core.score165_22, Erdos23Certificate89H8Core.score165_23, Erdos23Certificate89H8Core.score165_24, Erdos23Certificate89H8Core.score165_25, Erdos23Certificate89H8Core.score165_26, Erdos23Certificate89H8Core.score165_27]
  decide +kernel

end Erdos23Certificate89H8

