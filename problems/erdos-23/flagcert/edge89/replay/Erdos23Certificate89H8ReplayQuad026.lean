import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B26 : Matrix 8 := fromRows 8 #[18, 33, 72, 4, 129, 2, 4, 16]

def tags26_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK26_2 : checkFootprintTags B26 2 tags26_2 = true := by decide +kernel
theorem labelsOK26_2 : checkTagLabels models2 tags26_2 = true := by decide +kernel

def tags26_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (1, [2, 6, 0]), (0, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (3, [4, 0, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [4, 7, 1]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (1, [2, 6, 4]), (1, [4, 7, 2]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [4, 7, 3]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [4, 7, 5]), (1, [4, 7, 6]), (0, [5, 6, 7])]
theorem tagsOK26_3 : checkFootprintTags B26 3 tags26_3 = true := by decide +kernel
theorem labelsOK26_3 : checkTagLabels models3 tags26_3 = true := by decide +kernel

def tags26_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [1, 0, 5, 2]), (12, [0, 2, 6, 1]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [1, 0, 5, 3]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (13, [0, 4, 7, 1]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (1, [2, 3, 0, 5]), (3, [2, 3, 6, 0]), (1, [2, 3, 0, 7]), (1, [0, 4, 2, 5]), (12, [0, 2, 6, 4]), (3, [4, 0, 7, 2]), (1, [2, 6, 0, 5]), (0, [0, 2, 5, 7]), (1, [2, 6, 0, 7]), (1, [0, 4, 3, 5]), (1, [0, 4, 3, 6]), (3, [4, 0, 7, 3]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (3, [4, 0, 7, 5]), (3, [4, 0, 7, 6]), (0, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (12, [1, 2, 3, 5]), (3, [2, 3, 6, 1]), (1, [2, 3, 1, 7]), (1, [1, 5, 2, 4]), (1, [2, 6, 1, 4]), (1, [4, 7, 1, 2]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (1, [2, 6, 1, 7]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (1, [4, 7, 1, 3]), (1, [1, 5, 3, 6]), (1, [1, 5, 3, 7]), (0, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (12, [1, 4, 7, 5]), (1, [4, 7, 1, 6]), (1, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (3, [2, 3, 6, 4]), (12, [2, 4, 7, 3]), (3, [2, 3, 6, 5]), (1, [2, 3, 5, 7]), (3, [2, 3, 6, 7]), (1, [2, 6, 4, 5]), (1, [4, 7, 2, 5]), (12, [2, 4, 7, 6]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (1, [4, 7, 3, 5]), (1, [4, 7, 3, 6]), (0, [3, 5, 6, 7]), (1, [4, 7, 5, 6])]
theorem tagsOK26_4 : checkFootprintTags B26 4 tags26_4 = true := by decide +kernel
theorem labelsOK26_4 : checkTagLabels models4 tags26_4 = true := by decide +kernel

def tags26_6 : List (RootTag 8) := [(1185, [0, 1, 2, 3, 5, 4]), (1108, [0, 2, 3, 6, 1, 4]), (1185, [0, 4, 2, 3, 7, 1]), (1108, [1, 2, 3, 6, 0, 5]), (76, [1, 2, 3, 0, 5, 7]), (76, [2, 0, 1, 3, 6, 7]), (1185, [0, 1, 2, 6, 5, 4]), (86, [1, 4, 0, 7, 5, 2]), (1185, [0, 4, 2, 6, 7, 1]), (76, [1, 2, 6, 0, 5, 7]), (13, [0, 1, 5, 4, 3, 6]), (86, [1, 4, 0, 7, 5, 3]), (13, [0, 4, 7, 1, 3, 6]), (3, [1, 0, 5, 3, 6, 7]), (86, [1, 4, 0, 7, 5, 6]), (76, [2, 0, 4, 3, 6, 5]), (76, [4, 2, 3, 0, 7, 5]), (1108, [2, 4, 0, 7, 3, 6]), (3, [2, 3, 6, 0, 5, 7]), (76, [4, 2, 6, 0, 7, 5]), (3, [4, 0, 7, 3, 5, 6]), (76, [2, 1, 5, 3, 6, 4]), (1184, [1, 2, 4, 7, 3, 5]), (76, [2, 4, 7, 3, 6, 1]), (76, [2, 1, 5, 3, 6, 7]), (1184, [1, 2, 4, 7, 6, 5]), (12, [1, 4, 7, 5, 3, 6]), (76, [2, 4, 7, 3, 6, 5])]
theorem tagsOK26_6 : checkFootprintTags B26 6 tags26_6 = true := by decide +kernel
theorem labelsOK26_6 : checkTagLabels models6 tags26_6 = true := by decide +kernel


theorem score26_0 : Erdos23Certificate89H8.block0 B26 = (29691544443415303680000000000000) := by decide +kernel


theorem score26_1 : fastTagged1 B26 tags26_4 + 0 = (2015777381063204654387822373120) := by decide +kernel


theorem score26_2 : Erdos23Certificate89H8.independentPairScore B26 + (tg3 B26 tags26_6 + 0) = (-9291761849702698711960063680000) := by decide +kernel


theorem score26_3 : fastTagged4 B26 tags26_4 + 0 = (-1131915748788376110646004184960) := by decide +kernel


theorem score26_4 : taggedBlock4 B26 tags26_6 = (0) := by decide +kernel


theorem score26_5 : Erdos23Certificate89H8.block5 B26 = (0) := by decide +kernel


theorem score26_6 : taggedBlock6 B26 tags26_6 = (-37125703005094933647307708896000) := by decide +kernel


theorem score26_7 : taggedBlock7 B26 tags26_6 = (0) := by decide +kernel


theorem score26_8 : fastTagged15 B26 tags26_4 + 0 = (0) := by decide +kernel


theorem score26_9 : taggedBlock9 B26 tags26_6 = (1941109693182918720000000000000) := by decide +kernel


theorem score26_10 : fastTagged21 B26 tags26_4 + 0 = (170205188504211702739763712000) := by decide +kernel


theorem score26_11 : taggedBlock11 B26 tags26_6 = (46582078382527830407815334400000) := by decide +kernel


theorem score26_12 : taggedBlock12 B26 tags26_6 = (0) := by decide +kernel


theorem score26_13 : fastTagged29 B26 tags26_3 + 0 = (-1477793440620032968651177728000) := by decide +kernel


theorem score26_14 : fastTagged30 B26 tags26_4 + 0 = (-24443468375792692752808869565440) := by decide +kernel


theorem score26_15 : fastTagged31 B26 tags26_4 + 0 = (0) := by decide +kernel


theorem score26_16 : taggedBlock16 B26 tags26_6 = (30911673566969248325726805120000) := by decide +kernel


theorem score26_17 : fastTagged37 B26 tags26_3 + 0 = (1274334537421790972169320678400) := by decide +kernel


theorem score26_18 : taggedBlock18 B26 tags26_6 = (0) := by decide +kernel


theorem score26_19 : fastTagged43 B26 tags26_4 + 0 = (-7409847498240667847349592431360) := by decide +kernel


theorem score26_20 : taggedBlock20 B26 tags26_6 = (0) := by decide +kernel


theorem score26_21 : fastTagged48 B26 tags26_3 + 0 = (2382257890039340905008485376000) := by decide +kernel


theorem score26_22 : quadFast49 B26 tags26_2 + 0 = (-522291027107257581240920160000) := by decide +kernel


theorem score26_23 : taggedBlock23 B26 tags26_6 = (0) := by decide +kernel


theorem score26_24 : fastTagged51 B26 tags26_2 + 0 = (-1062414774070236953918736307200) := by decide +kernel


theorem score26_25 : Erdos23Certificate89H8.block25 B26 = (-38223137455804312704000000000000) := by decide +kernel


theorem score26_26 : taggedBlock26 B26 tags26_6 = (0) := by decide +kernel


theorem score26_27 : Erdos23Certificate89H8.compressedBlock27 B26 = (5594443600086190080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked26 : score (Erdos23Enumeration.matrix 8 0x2020861) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B26 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B26 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B26 x y = Erdos23Certificate89H8Core.B26 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B26 symmetric Erdos23Certificate89H8Core.tags26_2  Erdos23Certificate89H8Core.tags26_3  Erdos23Certificate89H8Core.tags26_4  Erdos23Certificate89H8Core.tags26_6
    Erdos23Certificate89H8Core.tagsOK26_2 Erdos23Certificate89H8Core.labelsOK26_2 Erdos23Certificate89H8Core.tagsOK26_3 Erdos23Certificate89H8Core.labelsOK26_3 Erdos23Certificate89H8Core.tagsOK26_4 Erdos23Certificate89H8Core.labelsOK26_4 Erdos23Certificate89H8Core.tagsOK26_6 Erdos23Certificate89H8Core.labelsOK26_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score26_0, Erdos23Certificate89H8Core.score26_1, Erdos23Certificate89H8Core.score26_2, Erdos23Certificate89H8Core.score26_3, Erdos23Certificate89H8Core.score26_4, Erdos23Certificate89H8Core.score26_5, Erdos23Certificate89H8Core.score26_6, Erdos23Certificate89H8Core.score26_7, Erdos23Certificate89H8Core.score26_8, Erdos23Certificate89H8Core.score26_9, Erdos23Certificate89H8Core.score26_10, Erdos23Certificate89H8Core.score26_11, Erdos23Certificate89H8Core.score26_12, Erdos23Certificate89H8Core.score26_13, Erdos23Certificate89H8Core.score26_14, Erdos23Certificate89H8Core.score26_15, Erdos23Certificate89H8Core.score26_16, Erdos23Certificate89H8Core.score26_17, Erdos23Certificate89H8Core.score26_18, Erdos23Certificate89H8Core.score26_19, Erdos23Certificate89H8Core.score26_20, Erdos23Certificate89H8Core.score26_21, Erdos23Certificate89H8Core.score26_22, Erdos23Certificate89H8Core.score26_23, Erdos23Certificate89H8Core.score26_24, Erdos23Certificate89H8Core.score26_25, Erdos23Certificate89H8Core.score26_26, Erdos23Certificate89H8Core.score26_27]
  decide +kernel

end Erdos23Certificate89H8

