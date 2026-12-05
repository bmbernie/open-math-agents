import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B76 : Matrix 8 := fromRows 8 #[6, 9, 17, 34, 68, 136, 144, 96]

def tags76_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK76_2 : checkFootprintTags B76 2 tags76_2 = true := by decide +kernel
theorem labelsOK76_2 : checkTagLabels models2 tags76_2 = true := by decide +kernel

def tags76_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [4, 6, 0]), (0, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (1, [6, 7, 0]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [4, 6, 1]), (0, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (1, [6, 7, 1]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (1, [6, 7, 2]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (1, [6, 7, 3]), (1, [4, 6, 5]), (1, [5, 7, 4]), (3, [6, 4, 7]), (3, [7, 5, 6])]
theorem tagsOK76_3 : checkFootprintTags B76 3 tags76_3 = true := by decide +kernel
theorem labelsOK76_3 : checkTagLabels models3 tags76_3 = true := by decide +kernel

def tags76_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (1, [0, 1, 4, 5]), (12, [0, 4, 6, 1]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (12, [0, 5, 7, 1]), (12, [0, 6, 7, 1]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (3, [2, 0, 4, 5]), (13, [2, 4, 6, 0]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (12, [0, 5, 7, 2]), (12, [0, 6, 7, 2]), (1, [3, 5, 0, 4]), (1, [4, 6, 0, 3]), (0, [0, 3, 4, 7]), (1, [3, 5, 0, 6]), (3, [5, 3, 7, 0]), (1, [6, 7, 0, 3]), (1, [4, 6, 0, 5]), (1, [5, 7, 0, 4]), (3, [6, 4, 7, 0]), (3, [7, 5, 6, 0]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (3, [4, 2, 6, 1]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (1, [6, 7, 1, 2]), (3, [3, 1, 5, 4]), (12, [1, 4, 6, 3]), (1, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [3, 5, 7, 1]), (12, [1, 6, 7, 3]), (1, [4, 6, 1, 5]), (1, [5, 7, 1, 4]), (3, [6, 4, 7, 1]), (3, [7, 5, 6, 1]), (12, [2, 3, 5, 4]), (3, [4, 2, 6, 3]), (1, [2, 4, 3, 7]), (1, [3, 5, 2, 6]), (3, [5, 3, 7, 2]), (1, [6, 7, 2, 3]), (3, [4, 2, 6, 5]), (12, [2, 5, 7, 4]), (13, [4, 6, 7, 2]), (3, [7, 5, 6, 2]), (12, [3, 4, 6, 5]), (3, [5, 3, 7, 4]), (3, [6, 4, 7, 3]), (13, [5, 7, 6, 3]), (13, [6, 7, 5, 4])]
theorem tagsOK76_4 : checkFootprintTags B76 4 tags76_4 = true := by decide +kernel
theorem labelsOK76_4 : checkTagLabels models4 tags76_4 = true := by decide +kernel

def tags76_6 : List (RootTag 8) := [(1196, [2, 3, 1, 0, 5, 4]), (1196, [1, 4, 2, 0, 6, 3]), (86, [1, 2, 0, 4, 3, 7]), (86, [0, 3, 1, 5, 2, 6]), (1196, [0, 5, 3, 1, 7, 2]), (1185, [0, 1, 6, 7, 3, 2]), (86, [0, 4, 2, 6, 1, 5]), (1185, [0, 2, 5, 7, 4, 1]), (1196, [0, 6, 4, 2, 7, 1]), (1108, [0, 7, 5, 6, 1, 2]), (1185, [1, 3, 4, 6, 5, 0]), (86, [1, 5, 3, 7, 0, 4]), (1108, [1, 6, 4, 7, 0, 3]), (1196, [1, 7, 5, 3, 6, 0]), (1185, [6, 7, 0, 1, 5, 4]), (1185, [2, 4, 3, 5, 6, 0]), (1108, [2, 5, 3, 7, 0, 4]), (86, [2, 6, 4, 7, 0, 3]), (1185, [5, 7, 0, 2, 6, 3]), (1196, [2, 7, 6, 4, 5, 0]), (86, [5, 6, 7, 4, 3, 0]), (1108, [3, 4, 2, 6, 1, 5]), (1185, [3, 5, 2, 4, 7, 1]), (1185, [4, 6, 1, 3, 7, 2]), (86, [3, 7, 5, 6, 1, 2]), (86, [4, 7, 6, 5, 2, 1]), (1196, [3, 6, 7, 5, 4, 1]), (1196, [4, 5, 7, 6, 3, 2])]
theorem tagsOK76_6 : checkFootprintTags B76 6 tags76_6 = true := by decide +kernel
theorem labelsOK76_6 : checkTagLabels models6 tags76_6 = true := by decide +kernel


theorem score76_0 : Erdos23Certificate89H8.block0 B76 = (3947430764153479680000000000000) := by decide +kernel


theorem score76_1 : fastTagged1 B76 tags76_4 + 0 = (-37864622227140785452131377233920) := by decide +kernel


theorem score76_2 : Erdos23Certificate89H8.independentPairScore B76 + (tg3 B76 tags76_6 + 0) = (0) := by decide +kernel


theorem score76_3 : fastTagged4 B76 tags76_4 + 0 = (1010539739470438973610396933120) := by decide +kernel


theorem score76_4 : taggedBlock4 B76 tags76_6 = (0) := by decide +kernel


theorem score76_5 : Erdos23Certificate89H8.block5 B76 = (0) := by decide +kernel


theorem score76_6 : taggedBlock6 B76 tags76_6 = (0) := by decide +kernel


theorem score76_7 : taggedBlock7 B76 tags76_6 = (0) := by decide +kernel


theorem score76_8 : fastTagged15 B76 tags76_4 + 0 = (0) := by decide +kernel


theorem score76_9 : taggedBlock9 B76 tags76_6 = (-315080716439301120000000000000) := by decide +kernel


theorem score76_10 : fastTagged21 B76 tags76_4 + 0 = (8351166582754028296250874163200) := by decide +kernel


theorem score76_11 : taggedBlock11 B76 tags76_6 = (17348945161338012285033772032000) := by decide +kernel


theorem score76_12 : taggedBlock12 B76 tags76_6 = (47538754966252070134364653056000) := by decide +kernel


theorem score76_13 : fastTagged29 B76 tags76_3 + 0 = (-5964216540613506046999662796800) := by decide +kernel


theorem score76_14 : fastTagged30 B76 tags76_4 + 0 = (-11714614082425460941301739110400) := by decide +kernel


theorem score76_15 : fastTagged31 B76 tags76_4 + 0 = (0) := by decide +kernel


theorem score76_16 : taggedBlock16 B76 tags76_6 = (-32799629929267301227469185536000) := by decide +kernel


theorem score76_17 : fastTagged37 B76 tags76_3 + 0 = (-1752619561395266900002867200000) := by decide +kernel


theorem score76_18 : taggedBlock18 B76 tags76_6 = (0) := by decide +kernel


theorem score76_19 : fastTagged43 B76 tags76_4 + 0 = (-9140400535318882679194897305600) := by decide +kernel


theorem score76_20 : taggedBlock20 B76 tags76_6 = (0) := by decide +kernel


theorem score76_21 : fastTagged48 B76 tags76_3 + 0 = (11820765879153203538661360742400) := by decide +kernel


theorem score76_22 : quadFast49 B76 tags76_2 + 0 = (2649694616906048276440829184000) := by decide +kernel


theorem score76_23 : taggedBlock23 B76 tags76_6 = (0) := by decide +kernel


theorem score76_24 : fastTagged51 B76 tags76_2 + 0 = (-6274376460394856583452863488000) := by decide +kernel


theorem score76_25 : Erdos23Certificate89H8.block25 B76 = (-28220619936342113280000000000000) := by decide +kernel


theorem score76_26 : taggedBlock26 B76 tags76_6 = (0) := by decide +kernel


theorem score76_27 : Erdos23Certificate89H8.compressedBlock27 B76 = (2858030969609249280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked76 : score (Erdos23Enumeration.matrix 8 0xc082113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B76 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B76 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B76 x y = Erdos23Certificate89H8Core.B76 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B76 symmetric Erdos23Certificate89H8Core.tags76_2  Erdos23Certificate89H8Core.tags76_3  Erdos23Certificate89H8Core.tags76_4  Erdos23Certificate89H8Core.tags76_6
    Erdos23Certificate89H8Core.tagsOK76_2 Erdos23Certificate89H8Core.labelsOK76_2 Erdos23Certificate89H8Core.tagsOK76_3 Erdos23Certificate89H8Core.labelsOK76_3 Erdos23Certificate89H8Core.tagsOK76_4 Erdos23Certificate89H8Core.labelsOK76_4 Erdos23Certificate89H8Core.tagsOK76_6 Erdos23Certificate89H8Core.labelsOK76_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score76_0, Erdos23Certificate89H8Core.score76_1, Erdos23Certificate89H8Core.score76_2, Erdos23Certificate89H8Core.score76_3, Erdos23Certificate89H8Core.score76_4, Erdos23Certificate89H8Core.score76_5, Erdos23Certificate89H8Core.score76_6, Erdos23Certificate89H8Core.score76_7, Erdos23Certificate89H8Core.score76_8, Erdos23Certificate89H8Core.score76_9, Erdos23Certificate89H8Core.score76_10, Erdos23Certificate89H8Core.score76_11, Erdos23Certificate89H8Core.score76_12, Erdos23Certificate89H8Core.score76_13, Erdos23Certificate89H8Core.score76_14, Erdos23Certificate89H8Core.score76_15, Erdos23Certificate89H8Core.score76_16, Erdos23Certificate89H8Core.score76_17, Erdos23Certificate89H8Core.score76_18, Erdos23Certificate89H8Core.score76_19, Erdos23Certificate89H8Core.score76_20, Erdos23Certificate89H8Core.score76_21, Erdos23Certificate89H8Core.score76_22, Erdos23Certificate89H8Core.score76_23, Erdos23Certificate89H8Core.score76_24, Erdos23Certificate89H8Core.score76_25, Erdos23Certificate89H8Core.score76_26, Erdos23Certificate89H8Core.score76_27]
  decide +kernel

end Erdos23Certificate89H8

