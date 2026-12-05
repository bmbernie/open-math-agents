import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B142 : Matrix 8 := fromRows 8 #[38, 73, 145, 18, 12, 193, 34, 36]

def tags142_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK142_2 : checkFootprintTags B142 2 tags142_2 = true := by decide +kernel
theorem labelsOK142_2 : checkTagLabels models2 tags142_2 = true := by decide +kernel

def tags142_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (3, [5, 0, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [2, 7, 1]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [6, 1, 5]), (1, [5, 7, 1]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 7, 3]), (1, [2, 4, 5]), (1, [2, 4, 6]), (3, [2, 4, 7]), (1, [5, 6, 2]), (3, [7, 2, 5]), (1, [2, 7, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [5, 7, 4]), (0, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK142_3 : checkFootprintTags B142 3 tags142_3 = true := by decide +kernel
theorem labelsOK142_3 : checkTagLabels models3 tags142_3 = true := by decide +kernel

def tags142_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (30, [0, 6, 1, 5]), (13, [0, 5, 7, 1]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (3, [2, 0, 7, 3]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (30, [0, 7, 2, 5]), (3, [2, 0, 7, 6]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (3, [5, 0, 6, 3]), (3, [5, 0, 7, 3]), (0, [0, 3, 6, 7]), (3, [5, 0, 6, 4]), (3, [5, 0, 7, 4]), (0, [0, 4, 6, 7]), (11, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (12, [1, 2, 7, 3]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (3, [2, 4, 7, 1]), (3, [6, 1, 5, 2]), (3, [7, 2, 5, 1]), (12, [1, 2, 7, 6]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 6, 5, 3]), (12, [1, 5, 7, 3]), (3, [1, 3, 6, 7]), (3, [6, 1, 5, 4]), (1, [5, 7, 1, 4]), (1, [1, 6, 4, 7]), (13, [5, 6, 1, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (13, [2, 4, 3, 7]), (1, [5, 6, 2, 3]), (3, [7, 2, 5, 3]), (1, [2, 7, 3, 6]), (12, [2, 5, 6, 4]), (13, [2, 7, 5, 4]), (3, [2, 4, 7, 6]), (13, [5, 7, 2, 6]), (12, [3, 5, 6, 4]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (3, [5, 6, 7, 3]), (3, [5, 6, 7, 4])]
theorem tagsOK142_4 : checkFootprintTags B142 4 tags142_4 = true := by decide +kernel
theorem labelsOK142_4 : checkTagLabels models4 tags142_4 = true := by decide +kernel

def tags142_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (1260, [2, 1, 3, 4, 0, 7]), (1197, [0, 1, 6, 5, 3, 2]), (3298, [0, 7, 1, 3, 2, 5]), (1110, [1, 2, 0, 7, 3, 6]), (3298, [0, 6, 2, 4, 1, 5]), (1197, [0, 2, 7, 5, 4, 1]), (1110, [2, 1, 0, 6, 4, 7]), (3448, [0, 6, 7, 5, 2, 1]), (3298, [1, 5, 3, 4, 0, 6]), (1196, [3, 5, 0, 1, 7, 4]), (77, [1, 3, 4, 0, 6, 7]), (1182, [1, 5, 0, 6, 7, 3]), (94, [5, 1, 0, 6, 7, 4]), (1196, [4, 5, 0, 2, 6, 3]), (3298, [2, 5, 4, 3, 0, 7]), (77, [2, 4, 3, 0, 7, 6]), (94, [5, 2, 0, 7, 6, 3]), (1182, [2, 5, 0, 7, 6, 4]), (1100, [5, 3, 4, 0, 6, 7]), (1196, [4, 6, 1, 3, 5, 2]), (1196, [3, 7, 2, 4, 5, 1]), (1196, [1, 2, 4, 3, 7, 6]), (1196, [1, 7, 5, 6, 2, 3]), (1196, [2, 6, 5, 7, 1, 4]), (1196, [3, 5, 6, 1, 7, 4]), (1196, [4, 5, 7, 2, 6, 3])]
theorem tagsOK142_6 : checkFootprintTags B142 6 tags142_6 = true := by decide +kernel
theorem labelsOK142_6 : checkTagLabels models6 tags142_6 = true := by decide +kernel


theorem score142_0 : Erdos23Certificate89H8.block0 B142 = (-21796682915108344320000000000000) := by decide +kernel


theorem score142_1 : fastTagged1 B142 tags142_4 + 0 = (268035264351630448398523607040) := by decide +kernel


theorem score142_2 : Erdos23Certificate89H8.independentPairScore B142 + (tg3 B142 tags142_6 + 0) = (0) := by decide +kernel


theorem score142_3 : fastTagged4 B142 tags142_4 + 0 = (-932950456874704810258458624960) := by decide +kernel


theorem score142_4 : taggedBlock4 B142 tags142_6 = (0) := by decide +kernel


theorem score142_5 : Erdos23Certificate89H8.block5 B142 = (-266245553235594240000000000000) := by decide +kernel


theorem score142_6 : taggedBlock6 B142 tags142_6 = (19759799038985809560450828288000) := by decide +kernel


theorem score142_7 : taggedBlock7 B142 tags142_6 = (0) := by decide +kernel


theorem score142_8 : fastTagged15 B142 tags142_4 + 0 = (4534049492908005910314423674880) := by decide +kernel


theorem score142_9 : taggedBlock9 B142 tags142_6 = (-12434389298250575040000000000000) := by decide +kernel


theorem score142_10 : fastTagged21 B142 tags142_4 + 0 = (-4686557123524849976183493968640) := by decide +kernel


theorem score142_11 : taggedBlock11 B142 tags142_6 = (12566936655511796254350665088000) := by decide +kernel


theorem score142_12 : taggedBlock12 B142 tags142_6 = (-8971701473459336524620434496000) := by decide +kernel


theorem score142_13 : memoGram29 B142 tags142_3 + 0 = (-6944820054239172183547254508800) := by decide +kernel


theorem score142_14 : fastTagged30 B142 tags142_4 + 0 = (403991090090978818272544465920) := by decide +kernel


theorem score142_15 : fastTagged31 B142 tags142_4 + 0 = (7584304906785645785895649670400) := by decide +kernel


theorem score142_16 : taggedBlock16 B142 tags142_6 = (553916112970937589926000640000) := by decide +kernel


theorem score142_17 : memoGram37 B142 tags142_3 + 0 = (19966548709010413883768722588800) := by decide +kernel


theorem score142_18 : taggedBlock18 B142 tags142_6 = (29833970553407845440000000000000) := by decide +kernel


theorem score142_19 : fastTagged43 B142 tags142_4 + 0 = (-3372058568809531797994809285120) := by decide +kernel


theorem score142_20 : taggedBlock20 B142 tags142_6 = (-12207147309857364480000000000000) := by decide +kernel


theorem score142_21 : memoGram48 B142 tags142_3 + 0 = (2073727173918736908609676531200) := by decide +kernel


theorem score142_22 : quadFast49 B142 tags142_2 + 0 = (-2907317793086291546951197824000) := by decide +kernel


theorem score142_23 : taggedBlock23 B142 tags142_6 = (0) := by decide +kernel


theorem score142_24 : memoGram51 B142 tags142_2 + 0 = (-389243701356938071504203974400) := by decide +kernel


theorem score142_25 : Erdos23Certificate89H8.block25 B142 = (-18103437610200569088000000000000) := by decide +kernel


theorem score142_26 : taggedBlock26 B142 tags142_6 = (0) := by decide +kernel


theorem score142_27 : Erdos23Certificate89H8.compressedBlock27 B142 = (-4650668853508782720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked142 : score (Erdos23Enumeration.matrix 8 0x4910713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B142 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B142 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B142 x y = Erdos23Certificate89H8Core.B142 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B142 symmetric Erdos23Certificate89H8Core.tags142_2  Erdos23Certificate89H8Core.tags142_3  Erdos23Certificate89H8Core.tags142_4  Erdos23Certificate89H8Core.tags142_6
    Erdos23Certificate89H8Core.tagsOK142_2 Erdos23Certificate89H8Core.labelsOK142_2 Erdos23Certificate89H8Core.tagsOK142_3 Erdos23Certificate89H8Core.labelsOK142_3 Erdos23Certificate89H8Core.tagsOK142_4 Erdos23Certificate89H8Core.labelsOK142_4 Erdos23Certificate89H8Core.tagsOK142_6 Erdos23Certificate89H8Core.labelsOK142_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score142_0, Erdos23Certificate89H8Core.score142_1, Erdos23Certificate89H8Core.score142_2, Erdos23Certificate89H8Core.score142_3, Erdos23Certificate89H8Core.score142_4, Erdos23Certificate89H8Core.score142_5, Erdos23Certificate89H8Core.score142_6, Erdos23Certificate89H8Core.score142_7, Erdos23Certificate89H8Core.score142_8, Erdos23Certificate89H8Core.score142_9, Erdos23Certificate89H8Core.score142_10, Erdos23Certificate89H8Core.score142_11, Erdos23Certificate89H8Core.score142_12, Erdos23Certificate89H8Core.score142_13, Erdos23Certificate89H8Core.score142_14, Erdos23Certificate89H8Core.score142_15, Erdos23Certificate89H8Core.score142_16, Erdos23Certificate89H8Core.score142_17, Erdos23Certificate89H8Core.score142_18, Erdos23Certificate89H8Core.score142_19, Erdos23Certificate89H8Core.score142_20, Erdos23Certificate89H8Core.score142_21, Erdos23Certificate89H8Core.score142_22, Erdos23Certificate89H8Core.score142_23, Erdos23Certificate89H8Core.score142_24, Erdos23Certificate89H8Core.score142_25, Erdos23Certificate89H8Core.score142_26, Erdos23Certificate89H8Core.score142_27]
  decide +kernel

end Erdos23Certificate89H8
