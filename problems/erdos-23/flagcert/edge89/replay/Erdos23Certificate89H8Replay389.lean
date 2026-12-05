import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B389 : Matrix 8 := fromRows 8 #[102, 153, 25, 38, 38, 25, 129, 66]

def tags389_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK389_2 : checkFootprintTags B389 2 tags389_2 = true := by decide +kernel
theorem labelsOK389_2 : checkTagLabels models2 tags389_2 = true := by decide +kernel

def tags389_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (3, [5, 0, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (3, [1, 4, 7]), (0, [1, 5, 6]), (1, [1, 7, 5]), (3, [7, 1, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK389_3 : checkFootprintTags B389 3 tags389_3 = true := by decide +kernel
theorem labelsOK389_3 : checkTagLabels models3 tags389_3 = true := by decide +kernel

def tags389_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (13, [0, 1, 4, 6]), (11, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 1, 7, 5]), (30, [0, 7, 1, 6]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (13, [0, 6, 7, 2]), (11, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (3, [5, 0, 3, 7]), (3, [6, 0, 7, 3]), (13, [0, 5, 4, 6]), (3, [5, 0, 4, 7]), (3, [6, 0, 7, 4]), (13, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (11, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (3, [7, 1, 6, 2]), (30, [1, 5, 3, 4]), (3, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [1, 3, 5, 7]), (13, [1, 7, 6, 3]), (3, [4, 1, 5, 6]), (13, [1, 4, 5, 7]), (13, [1, 7, 6, 4]), (3, [7, 1, 6, 5]), (30, [2, 5, 3, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (12, [2, 6, 7, 3]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (12, [2, 6, 7, 4]), (1, [6, 7, 2, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (12, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK389_4 : checkFootprintTags B389 4 tags389_4 = true := by decide +kernel
theorem labelsOK389_4 : checkTagLabels models4 tags389_4 = true := by decide +kernel

def tags389_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (1246, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (3302, [0, 3, 1, 7, 2, 5]), (3448, [0, 3, 7, 1, 6, 2]), (1246, [0, 4, 1, 2, 5, 6]), (3302, [0, 4, 1, 7, 2, 5]), (3448, [0, 4, 7, 1, 6, 2]), (1118, [0, 7, 1, 6, 2, 5]), (3302, [1, 5, 0, 6, 3, 4]), (1246, [1, 5, 0, 3, 4, 7]), (1118, [1, 6, 0, 7, 3, 4]), (3448, [0, 3, 7, 1, 6, 5]), (3448, [0, 4, 7, 1, 6, 5]), (3302, [2, 5, 0, 6, 3, 4]), (222, [2, 5, 0, 3, 4, 7]), (1110, [2, 6, 0, 7, 3, 4]), (3298, [0, 3, 6, 7, 2, 5]), (3298, [0, 4, 6, 7, 2, 5]), (1110, [5, 6, 0, 7, 3, 4]), (222, [3, 4, 1, 2, 5, 6]), (3302, [3, 4, 1, 7, 2, 5]), (3298, [1, 2, 7, 6, 3, 4]), (1110, [3, 7, 1, 6, 2, 5]), (1110, [4, 7, 1, 6, 2, 5]), (3298, [1, 5, 7, 6, 3, 4]), (3296, [2, 5, 6, 7, 3, 4])]
theorem tagsOK389_6 : checkFootprintTags B389 6 tags389_6 = true := by decide +kernel
theorem labelsOK389_6 : checkTagLabels models6 tags389_6 = true := by decide +kernel


theorem score389_0 : Erdos23Certificate89H8.block0 B389 = (-47540796594370168320000000000000) := by decide +kernel


theorem score389_1 : fastTagged1 B389 tags389_4 + 0 = (75021834351577066741619758080) := by decide +kernel


theorem score389_2 : Erdos23Certificate89H8.independentPairScore B389 + (tg3 B389 tags389_6 + 0) = (0) := by decide +kernel


theorem score389_3 : fastTagged4 B389 tags389_4 + 0 = (-455156201525925307282709936640) := by decide +kernel


theorem score389_4 : taggedBlock4 B389 tags389_6 = (-21590172997114090316128961472000) := by decide +kernel


theorem score389_5 : Erdos23Certificate89H8.block5 B389 = (-2870239760410176000000000000000) := by decide +kernel


theorem score389_6 : taggedBlock6 B389 tags389_6 = (98068113391573039370121252864000) := by decide +kernel


theorem score389_7 : taggedBlock7 B389 tags389_6 = (0) := by decide +kernel


theorem score389_8 : fastTagged15 B389 tags389_4 + 0 = (-26790949790324414914283871206400) := by decide +kernel


theorem score389_9 : taggedBlock9 B389 tags389_6 = (0) := by decide +kernel


theorem score389_10 : fastTagged21 B389 tags389_4 + 0 = (-8477545869911330437872409297920) := by decide +kernel


theorem score389_11 : taggedBlock11 B389 tags389_6 = (68444864309973859239349230336000) := by decide +kernel


theorem score389_12 : taggedBlock12 B389 tags389_6 = (63315728231359887360000000000000) := by decide +kernel


theorem score389_13 : fastTagged29 B389 tags389_3 + 0 = (5543791195906720191540241382400) := by decide +kernel


theorem score389_14 : fastTagged30 B389 tags389_4 + 0 = (956395375254074696100179120640) := by decide +kernel


theorem score389_15 : fastTagged31 B389 tags389_4 + 0 = (-21464094778095967751670851235840) := by decide +kernel


theorem score389_16 : taggedBlock16 B389 tags389_6 = (0) := by decide +kernel


theorem score389_17 : fastTagged37 B389 tags389_3 + 0 = (-1162544129242944884416606348800) := by decide +kernel


theorem score389_18 : taggedBlock18 B389 tags389_6 = (-60271159583321615630358252288000) := by decide +kernel


theorem score389_19 : fastTagged43 B389 tags389_4 + 0 = (-15131460863477134487738258979840) := by decide +kernel


theorem score389_20 : taggedBlock20 B389 tags389_6 = (0) := by decide +kernel


theorem score389_21 : fastTagged48 B389 tags389_3 + 0 = (7584537941161110385151760556800) := by decide +kernel


theorem score389_22 : fastTagged49 B389 tags389_2 + 0 = (-3125010310372541797365253248000) := by decide +kernel


theorem score389_23 : taggedBlock23 B389 tags389_6 = (1895414771843873280000000000000) := by decide +kernel


theorem score389_24 : fastTagged51 B389 tags389_2 + 0 = (-1313733052875402080654847206400) := by decide +kernel


theorem score389_25 : Erdos23Certificate89H8.block25 B389 = (-36103836156500496384000000000000) := by decide +kernel


theorem score389_26 : taggedBlock26 B389 tags389_6 = (0) := by decide +kernel


theorem score389_27 : Erdos23Certificate89H8.compressedBlock27 B389 = (309113278627950720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked389 : score (Erdos23Enumeration.matrix 8 0x840e5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B389 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B389 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B389 x y = Erdos23Certificate89H8Core.B389 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B389 symmetric Erdos23Certificate89H8Core.tags389_2  Erdos23Certificate89H8Core.tags389_3  Erdos23Certificate89H8Core.tags389_4  Erdos23Certificate89H8Core.tags389_6
    Erdos23Certificate89H8Core.tagsOK389_2 Erdos23Certificate89H8Core.labelsOK389_2 Erdos23Certificate89H8Core.tagsOK389_3 Erdos23Certificate89H8Core.labelsOK389_3 Erdos23Certificate89H8Core.tagsOK389_4 Erdos23Certificate89H8Core.labelsOK389_4 Erdos23Certificate89H8Core.tagsOK389_6 Erdos23Certificate89H8Core.labelsOK389_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score389_0, Erdos23Certificate89H8Core.score389_1, Erdos23Certificate89H8Core.score389_2, Erdos23Certificate89H8Core.score389_3, Erdos23Certificate89H8Core.score389_4, Erdos23Certificate89H8Core.score389_5, Erdos23Certificate89H8Core.score389_6, Erdos23Certificate89H8Core.score389_7, Erdos23Certificate89H8Core.score389_8, Erdos23Certificate89H8Core.score389_9, Erdos23Certificate89H8Core.score389_10, Erdos23Certificate89H8Core.score389_11, Erdos23Certificate89H8Core.score389_12, Erdos23Certificate89H8Core.score389_13, Erdos23Certificate89H8Core.score389_14, Erdos23Certificate89H8Core.score389_15, Erdos23Certificate89H8Core.score389_16, Erdos23Certificate89H8Core.score389_17, Erdos23Certificate89H8Core.score389_18, Erdos23Certificate89H8Core.score389_19, Erdos23Certificate89H8Core.score389_20, Erdos23Certificate89H8Core.score389_21, Erdos23Certificate89H8Core.score389_22, Erdos23Certificate89H8Core.score389_23, Erdos23Certificate89H8Core.score389_24, Erdos23Certificate89H8Core.score389_25, Erdos23Certificate89H8Core.score389_26, Erdos23Certificate89H8Core.score389_27]
  decide +kernel

end Erdos23Certificate89H8
