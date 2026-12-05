import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B378 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 198, 73, 48, 16]

def tags378_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (1, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK378_2 : checkFootprintTags B378 2 tags378_2 = true := by decide +kernel
theorem labelsOK378_2 : checkTagLabels models2 tags378_2 = true := by decide +kernel

def tags378_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [4, 6, 0]), (1, [4, 7, 0]), (3, [5, 0, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (3, [4, 1, 7]), (1, [5, 6, 1]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (3, [4, 2, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (1, [4, 7, 3]), (3, [5, 3, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (3, [6, 4, 5]), (1, [4, 7, 5]), (3, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK378_3 : checkFootprintTags B378 3 tags378_3 = true := by decide +kernel
theorem labelsOK378_3 : checkTagLabels models3 tags378_3 = true := by decide +kernel

def tags378_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [1, 4, 6, 0]), (13, [1, 4, 7, 0]), (13, [0, 5, 6, 1]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [2, 4, 6, 0]), (13, [2, 4, 7, 0]), (13, [0, 5, 6, 2]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (1, [4, 6, 0, 3]), (1, [4, 7, 0, 3]), (11, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (13, [5, 6, 4, 0]), (12, [0, 4, 7, 5]), (3, [4, 6, 7, 0]), (3, [5, 0, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (1, [5, 6, 1, 2]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (13, [1, 4, 7, 3]), (13, [3, 5, 6, 1]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (13, [4, 6, 5, 1]), (3, [4, 1, 7, 5]), (11, [4, 1, 6, 7]), (1, [5, 6, 1, 7]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (13, [2, 4, 7, 3]), (13, [3, 5, 6, 2]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (13, [4, 6, 5, 2]), (3, [4, 2, 7, 5]), (11, [4, 2, 6, 7]), (1, [5, 6, 2, 7]), (13, [5, 6, 4, 3]), (12, [3, 4, 7, 5]), (3, [4, 6, 7, 3]), (3, [5, 3, 6, 7]), (13, [4, 6, 5, 7])]
theorem tagsOK378_4 : checkFootprintTags B378 4 tags378_4 = true := by decide +kernel
theorem labelsOK378_4 : checkTagLabels models4 tags378_4 = true := by decide +kernel

def tags378_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 4, 6, 0, 3]), (3302, [1, 2, 4, 7, 0, 3]), (3302, [0, 3, 5, 6, 1, 2]), (222, [0, 3, 1, 2, 5, 7]), (30, [0, 3, 1, 2, 6, 7]), (3308, [0, 4, 6, 5, 1, 2]), (1182, [0, 4, 1, 2, 7, 5]), (1118, [4, 0, 1, 2, 6, 7]), (77, [0, 5, 6, 1, 2, 7]), (3308, [1, 5, 6, 4, 0, 3]), (3298, [1, 5, 4, 7, 0, 3]), (1109, [1, 4, 6, 7, 0, 3]), (94, [5, 1, 0, 3, 6, 7]), (1260, [4, 0, 5, 6, 1, 7]), (3308, [2, 5, 6, 4, 0, 3]), (3298, [2, 5, 4, 7, 0, 3]), (1109, [2, 4, 6, 7, 0, 3]), (94, [5, 2, 0, 3, 6, 7]), (1260, [4, 0, 5, 6, 2, 7]), (1110, [5, 4, 6, 7, 0, 3]), (3308, [3, 4, 6, 5, 1, 2]), (1182, [3, 4, 1, 2, 7, 5]), (1118, [4, 3, 1, 2, 6, 7]), (77, [3, 5, 6, 1, 2, 7]), (1101, [4, 6, 5, 1, 2, 7]), (1260, [4, 3, 5, 6, 1, 7]), (1260, [4, 3, 5, 6, 2, 7])]
theorem tagsOK378_6 : checkFootprintTags B378 6 tags378_6 = true := by decide +kernel
theorem labelsOK378_6 : checkTagLabels models6 tags378_6 = true := by decide +kernel


theorem score378_0 : Erdos23Certificate89H8.block0 B378 = (-34668739754739256320000000000000) := by decide +kernel


theorem score378_1 : fastTagged1 B378 tags378_4 + 0 = (4880814760941983763349641649920) := by decide +kernel


theorem score378_2 : Erdos23Certificate89H8.independentPairScore B378 + (tg3 B378 tags378_6 + 0) = (0) := by decide +kernel


theorem score378_3 : fastTagged4 B378 tags378_4 + 0 = (-383124257010365183393793820800) := by decide +kernel


theorem score378_4 : taggedBlock4 B378 tags378_6 = (-6059932643625336938894715360000) := by decide +kernel


theorem score378_5 : Erdos23Certificate89H8.block5 B378 = (887054739314768640000000000000) := by decide +kernel


theorem score378_6 : taggedBlock6 B378 tags378_6 = (-16982765386566801717118164480000) := by decide +kernel


theorem score378_7 : taggedBlock7 B378 tags378_6 = (0) := by decide +kernel


theorem score378_8 : fastTagged15 B378 tags378_4 + 0 = (-2736490017803411312040178183680) := by decide +kernel


theorem score378_9 : taggedBlock9 B378 tags378_6 = (-16788261273466636800000000000000) := by decide +kernel


theorem score378_10 : fastTagged21 B378 tags378_4 + 0 = (10478115982974523368438926945280) := by decide +kernel


theorem score378_11 : taggedBlock11 B378 tags378_6 = (-6232734928055421709860004992000) := by decide +kernel


theorem score378_12 : taggedBlock12 B378 tags378_6 = (39557010459989151360000000000000) := by decide +kernel


theorem score378_13 : fastTagged29 B378 tags378_3 + 0 = (4901064211334809328126780217600) := by decide +kernel


theorem score378_14 : fastTagged30 B378 tags378_4 + 0 = (-6300333389069869914213623919360) := by decide +kernel


theorem score378_15 : fastTagged31 B378 tags378_4 + 0 = (-7887761454983733254799836263680) := by decide +kernel


theorem score378_16 : taggedBlock16 B378 tags378_6 = (-1456331186818957680000000000000) := by decide +kernel


theorem score378_17 : fastTagged37 B378 tags378_3 + 0 = (6545893177106465511095263728000) := by decide +kernel


theorem score378_18 : taggedBlock18 B378 tags378_6 = (35046214435704447360000000000000) := by decide +kernel


theorem score378_19 : fastTagged43 B378 tags378_4 + 0 = (2011940974425166447569253079040) := by decide +kernel


theorem score378_20 : taggedBlock20 B378 tags378_6 = (11087108146091577600000000000000) := by decide +kernel


theorem score378_21 : fastTagged48 B378 tags378_3 + 0 = (-3064288141953834534941342448000) := by decide +kernel


theorem score378_22 : fastTagged49 B378 tags378_2 + 0 = (59256597735630375268890240000) := by decide +kernel


theorem score378_23 : taggedBlock23 B378 tags378_6 = (9513524143293287040000000000000) := by decide +kernel


theorem score378_24 : fastTagged51 B378 tags378_2 + 0 = (2484977903309441600216699558400) := by decide +kernel


theorem score378_25 : Erdos23Certificate89H8.block25 B378 = (-20124262489858192512000000000000) := by decide +kernel


theorem score378_26 : taggedBlock26 B378 tags378_6 = (0) := by decide +kernel


theorem score378_27 : Erdos23Certificate89H8.compressedBlock27 B378 = (-4870691220418752960000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked378 : score (Erdos23Enumeration.matrix 8 0x21825b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B378 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B378 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B378 x y = Erdos23Certificate89H8Core.B378 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B378 symmetric Erdos23Certificate89H8Core.tags378_2  Erdos23Certificate89H8Core.tags378_3  Erdos23Certificate89H8Core.tags378_4  Erdos23Certificate89H8Core.tags378_6
    Erdos23Certificate89H8Core.tagsOK378_2 Erdos23Certificate89H8Core.labelsOK378_2 Erdos23Certificate89H8Core.tagsOK378_3 Erdos23Certificate89H8Core.labelsOK378_3 Erdos23Certificate89H8Core.tagsOK378_4 Erdos23Certificate89H8Core.labelsOK378_4 Erdos23Certificate89H8Core.tagsOK378_6 Erdos23Certificate89H8Core.labelsOK378_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score378_0, Erdos23Certificate89H8Core.score378_1, Erdos23Certificate89H8Core.score378_2, Erdos23Certificate89H8Core.score378_3, Erdos23Certificate89H8Core.score378_4, Erdos23Certificate89H8Core.score378_5, Erdos23Certificate89H8Core.score378_6, Erdos23Certificate89H8Core.score378_7, Erdos23Certificate89H8Core.score378_8, Erdos23Certificate89H8Core.score378_9, Erdos23Certificate89H8Core.score378_10, Erdos23Certificate89H8Core.score378_11, Erdos23Certificate89H8Core.score378_12, Erdos23Certificate89H8Core.score378_13, Erdos23Certificate89H8Core.score378_14, Erdos23Certificate89H8Core.score378_15, Erdos23Certificate89H8Core.score378_16, Erdos23Certificate89H8Core.score378_17, Erdos23Certificate89H8Core.score378_18, Erdos23Certificate89H8Core.score378_19, Erdos23Certificate89H8Core.score378_20, Erdos23Certificate89H8Core.score378_21, Erdos23Certificate89H8Core.score378_22, Erdos23Certificate89H8Core.score378_23, Erdos23Certificate89H8Core.score378_24, Erdos23Certificate89H8Core.score378_25, Erdos23Certificate89H8Core.score378_26, Erdos23Certificate89H8Core.score378_27]
  decide +kernel

end Erdos23Certificate89H8
