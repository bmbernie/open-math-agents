import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B160 : Matrix 8 := fromRows 8 #[134, 105, 113, 18, 12, 6, 6, 1]

def tags160_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK160_2 : checkFootprintTags B160 2 tags160_2 = true := by decide +kernel
theorem labelsOK160_2 : checkTagLabels models2 tags160_2 = true := by decide +kernel

def tags160_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 7, 3]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK160_3 : checkFootprintTags B160 3 tags160_3 = true := by decide +kernel
theorem labelsOK160_3 : checkTagLabels models3 tags160_3 = true := by decide +kernel

def tags160_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (3, [0, 1, 7, 4]), (11, [1, 0, 5, 6]), (13, [0, 1, 5, 7]), (13, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [2, 0, 6, 3]), (3, [0, 2, 7, 3]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (11, [2, 0, 5, 6]), (13, [0, 2, 5, 7]), (13, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (12, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (1, [0, 7, 3, 5]), (1, [0, 7, 3, 6]), (0, [0, 4, 5, 6]), (1, [0, 7, 4, 5]), (1, [0, 7, 4, 6]), (1, [0, 7, 5, 6]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [1, 6, 2, 3]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (30, [1, 2, 5, 6]), (3, [5, 1, 2, 7]), (3, [6, 1, 2, 7]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (3, [1, 5, 6, 4]), (1, [1, 5, 4, 7]), (1, [1, 6, 4, 7]), (3, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (13, [2, 4, 3, 6]), (3, [4, 2, 3, 7]), (3, [2, 5, 6, 3]), (1, [2, 5, 3, 7]), (1, [2, 6, 3, 7]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK160_4 : checkFootprintTags B160 4 tags160_4 = true := by decide +kernel
theorem labelsOK160_4 : checkTagLabels models4 tags160_4 = true := by decide +kernel

def tags160_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [1, 2, 4, 3, 0, 6]), (1260, [0, 3, 4, 2, 1, 7]), (1246, [1, 2, 0, 5, 6, 3]), (1197, [0, 1, 5, 2, 3, 7]), (1197, [0, 1, 6, 2, 3, 7]), (1246, [2, 1, 0, 5, 6, 4]), (1197, [0, 2, 5, 1, 4, 7]), (1197, [0, 2, 6, 1, 4, 7]), (3302, [1, 2, 0, 7, 5, 6]), (1101, [1, 3, 4, 0, 5, 6]), (1187, [1, 0, 3, 4, 7, 5]), (1187, [1, 0, 3, 4, 7, 6]), (1101, [1, 0, 7, 3, 5, 6]), (77, [1, 0, 7, 5, 6, 4]), (1101, [2, 4, 3, 0, 5, 6]), (1187, [2, 0, 4, 3, 7, 5]), (1187, [2, 0, 4, 3, 7, 6]), (77, [2, 0, 7, 5, 6, 3]), (1101, [2, 0, 7, 4, 5, 6]), (12, [0, 3, 4, 7, 5, 6]), (3308, [1, 2, 4, 3, 5, 6]), (236, [1, 2, 4, 3, 5, 7]), (236, [1, 2, 4, 3, 6, 7]), (94, [1, 2, 5, 6, 3, 7]), (94, [2, 1, 5, 6, 4, 7]), (77, [1, 3, 4, 5, 6, 7]), (77, [2, 4, 3, 5, 6, 7])]
theorem tagsOK160_6 : checkFootprintTags B160 6 tags160_6 = true := by decide +kernel
theorem labelsOK160_6 : checkTagLabels models6 tags160_6 = true := by decide +kernel


theorem score160_0 : Erdos23Certificate89H8.block0 B160 = (-21796682915108344320000000000000) := by decide +kernel


theorem score160_1 : fastTagged1 B160 tags160_4 + 0 = (5612822538018552810528142296960) := by decide +kernel


theorem score160_2 : Erdos23Certificate89H8.independentPairScore B160 + (tg3 B160 tags160_6 + 0) = (0) := by decide +kernel


theorem score160_3 : fastTagged4 B160 tags160_4 + 0 = (-216700302733860390448086357120) := by decide +kernel


theorem score160_4 : taggedBlock4 B160 tags160_6 = (0) := by decide +kernel


theorem score160_5 : Erdos23Certificate89H8.block5 B160 = (857158854148396800000000000000) := by decide +kernel


theorem score160_6 : taggedBlock6 B160 tags160_6 = (-22110829221025974724452799488000) := by decide +kernel


theorem score160_7 : taggedBlock7 B160 tags160_6 = (0) := by decide +kernel


theorem score160_8 : fastTagged15 B160 tags160_4 + 0 = (-2466225724030172611944689831040) := by decide +kernel


theorem score160_9 : taggedBlock9 B160 tags160_6 = (-26570613598818791040000000000000) := by decide +kernel


theorem score160_10 : fastTagged21 B160 tags160_4 + 0 = (-11088453554286821880517675987200) := by decide +kernel


theorem score160_11 : taggedBlock11 B160 tags160_6 = (-2165886444972096000000000000000) := by decide +kernel


theorem score160_12 : taggedBlock12 B160 tags160_6 = (60512519428135568640000000000000) := by decide +kernel


theorem score160_13 : memoGram29 B160 tags160_3 + 0 = (-7211964428921112659089526188800) := by decide +kernel


theorem score160_14 : fastTagged30 B160 tags160_4 + 0 = (-4970083007938566687064320015360) := by decide +kernel


theorem score160_15 : fastTagged31 B160 tags160_4 + 0 = (3670069477719780581033401524480) := by decide +kernel


theorem score160_16 : taggedBlock16 B160 tags160_6 = (0) := by decide +kernel


theorem score160_17 : memoGram37 B160 tags160_3 + 0 = (-1450816560424767724384717382400) := by decide +kernel


theorem score160_18 : taggedBlock18 B160 tags160_6 = (16554885541618152960000000000000) := by decide +kernel


theorem score160_19 : fastTagged43 B160 tags160_4 + 0 = (-7133812021273928837837087623680) := by decide +kernel


theorem score160_20 : taggedBlock20 B160 tags160_6 = (12620133137142558720000000000000) := by decide +kernel


theorem score160_21 : memoGram48 B160 tags160_3 + 0 = (1521298868562056029254173164800) := by decide +kernel


theorem score160_22 : quadFast49 B160 tags160_2 + 0 = (-2686218101856624786300799488000) := by decide +kernel


theorem score160_23 : taggedBlock23 B160 tags160_6 = (0) := by decide +kernel


theorem score160_24 : memoGram51 B160 tags160_2 + 0 = (-80402554005046386431565139200) := by decide +kernel


theorem score160_25 : Erdos23Certificate89H8.block25 B160 = (5671261155282662016000000000000) := by decide +kernel


theorem score160_26 : taggedBlock26 B160 tags160_6 = (0) := by decide +kernel


theorem score160_27 : Erdos23Certificate89H8.compressedBlock27 B160 = (2835706882583836800000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked160 : score (Erdos23Enumeration.matrix 8 0x231b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B160 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B160 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B160 x y = Erdos23Certificate89H8Core.B160 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B160 symmetric Erdos23Certificate89H8Core.tags160_2  Erdos23Certificate89H8Core.tags160_3  Erdos23Certificate89H8Core.tags160_4  Erdos23Certificate89H8Core.tags160_6
    Erdos23Certificate89H8Core.tagsOK160_2 Erdos23Certificate89H8Core.labelsOK160_2 Erdos23Certificate89H8Core.tagsOK160_3 Erdos23Certificate89H8Core.labelsOK160_3 Erdos23Certificate89H8Core.tagsOK160_4 Erdos23Certificate89H8Core.labelsOK160_4 Erdos23Certificate89H8Core.tagsOK160_6 Erdos23Certificate89H8Core.labelsOK160_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score160_0, Erdos23Certificate89H8Core.score160_1, Erdos23Certificate89H8Core.score160_2, Erdos23Certificate89H8Core.score160_3, Erdos23Certificate89H8Core.score160_4, Erdos23Certificate89H8Core.score160_5, Erdos23Certificate89H8Core.score160_6, Erdos23Certificate89H8Core.score160_7, Erdos23Certificate89H8Core.score160_8, Erdos23Certificate89H8Core.score160_9, Erdos23Certificate89H8Core.score160_10, Erdos23Certificate89H8Core.score160_11, Erdos23Certificate89H8Core.score160_12, Erdos23Certificate89H8Core.score160_13, Erdos23Certificate89H8Core.score160_14, Erdos23Certificate89H8Core.score160_15, Erdos23Certificate89H8Core.score160_16, Erdos23Certificate89H8Core.score160_17, Erdos23Certificate89H8Core.score160_18, Erdos23Certificate89H8Core.score160_19, Erdos23Certificate89H8Core.score160_20, Erdos23Certificate89H8Core.score160_21, Erdos23Certificate89H8Core.score160_22, Erdos23Certificate89H8Core.score160_23, Erdos23Certificate89H8Core.score160_24, Erdos23Certificate89H8Core.score160_25, Erdos23Certificate89H8Core.score160_26, Erdos23Certificate89H8Core.score160_27]
  decide +kernel

end Erdos23Certificate89H8

