import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B69 : Matrix 8 := fromRows 8 #[14, 17, 1, 1, 34, 208, 32, 32]

def tags69_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK69_2 : checkFootprintTags B69 2 tags69_2 = true := by decide +kernel
theorem labelsOK69_2 : checkTagLabels models2 tags69_2 = true := by decide +kernel

def tags69_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [5, 6, 0]), (1, [5, 7, 0]), (0, [0, 6, 7]), (0, [1, 2, 3]), (1, [1, 4, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [5, 6, 1]), (1, [5, 7, 1]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 4, 7]), (1, [5, 6, 2]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [5, 6, 3]), (1, [5, 7, 3]), (0, [3, 6, 7]), (3, [5, 4, 6]), (3, [5, 4, 7]), (0, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK69_3 : checkFootprintTags B69 3 tags69_3 = true := by decide +kernel
theorem labelsOK69_3 : checkTagLabels models3 tags69_3 = true := by decide +kernel

def tags69_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (13, [0, 1, 4, 2]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 4, 3]), (3, [0, 1, 3, 5]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (13, [1, 4, 5, 0]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (12, [0, 5, 6, 1]), (12, [0, 5, 7, 1]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (12, [0, 4, 5, 2]), (1, [0, 2, 4, 6]), (1, [0, 2, 4, 7]), (12, [0, 5, 6, 2]), (12, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (12, [0, 4, 5, 3]), (1, [0, 3, 4, 6]), (1, [0, 3, 4, 7]), (12, [0, 5, 6, 3]), (12, [0, 5, 7, 3]), (1, [0, 3, 6, 7]), (3, [5, 4, 6, 0]), (3, [5, 4, 7, 0]), (0, [0, 4, 6, 7]), (3, [5, 6, 7, 0]), (1, [1, 4, 2, 3]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (3, [4, 1, 5, 2]), (1, [1, 4, 2, 6]), (1, [1, 4, 2, 7]), (1, [5, 6, 1, 2]), (1, [5, 7, 1, 2]), (0, [1, 2, 6, 7]), (3, [4, 1, 5, 3]), (1, [1, 4, 3, 6]), (1, [1, 4, 3, 7]), (1, [5, 6, 1, 3]), (1, [5, 7, 1, 3]), (0, [1, 3, 6, 7]), (13, [4, 5, 6, 1]), (13, [4, 5, 7, 1]), (1, [1, 4, 6, 7]), (3, [5, 6, 7, 1]), (1, [4, 5, 2, 3]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (1, [5, 6, 2, 3]), (1, [5, 7, 2, 3]), (0, [2, 3, 6, 7]), (3, [5, 4, 6, 2]), (3, [5, 4, 7, 2]), (0, [2, 4, 6, 7]), (3, [5, 6, 7, 2]), (3, [5, 4, 6, 3]), (3, [5, 4, 7, 3]), (0, [3, 4, 6, 7]), (3, [5, 6, 7, 3]), (11, [5, 4, 6, 7])]
theorem tagsOK69_4 : checkFootprintTags B69 4 tags69_4 = true := by decide +kernel
theorem labelsOK69_4 : checkTagLabels models4 tags69_4 = true := by decide +kernel

def tags69_6 : List (RootTag 8) := [(1110, [0, 4, 1, 5, 2, 3]), (77, [0, 1, 4, 2, 3, 6]), (77, [0, 1, 4, 2, 3, 7]), (1100, [0, 5, 6, 1, 2, 3]), (1100, [0, 5, 7, 1, 2, 3]), (11, [0, 1, 2, 3, 6, 7]), (1196, [0, 5, 4, 1, 6, 2]), (1196, [0, 5, 4, 1, 7, 2]), (13, [0, 1, 4, 2, 6, 7]), (1108, [0, 5, 6, 7, 1, 2]), (1196, [0, 5, 4, 1, 6, 3]), (1196, [0, 5, 4, 1, 7, 3]), (13, [0, 1, 4, 3, 6, 7]), (1108, [0, 5, 6, 7, 1, 3]), (1110, [5, 1, 4, 0, 6, 7]), (1108, [0, 5, 4, 6, 2, 3]), (1108, [0, 5, 4, 7, 2, 3]), (3, [0, 2, 3, 4, 6, 7]), (1108, [0, 5, 6, 7, 2, 3]), (1100, [5, 0, 2, 4, 6, 7]), (1100, [5, 0, 3, 4, 6, 7]), (13, [4, 5, 6, 1, 2, 3]), (13, [4, 5, 7, 1, 2, 3]), (1, [1, 4, 2, 3, 6, 7]), (3, [5, 6, 7, 1, 2, 3]), (77, [5, 4, 1, 6, 7, 2]), (77, [5, 4, 1, 6, 7, 3]), (11, [5, 4, 6, 7, 2, 3])]
theorem tagsOK69_6 : checkFootprintTags B69 6 tags69_6 = true := by decide +kernel
theorem labelsOK69_6 : checkTagLabels models6 tags69_6 = true := by decide +kernel


theorem score69_0 : Erdos23Certificate89H8.block0 B69 = (16819487603784391680000000000000) := by decide +kernel


theorem score69_1 : fastTagged1 B69 tags69_4 + 0 = (3004252115713530855274731168000) := by decide +kernel


theorem score69_2 : Erdos23Certificate89H8.independentPairScore B69 + (tg3 B69 tags69_6 + 0) = (0) := by decide +kernel


theorem score69_3 : fastTagged4 B69 tags69_4 + 0 = (3115590467636358766596371343360) := by decide +kernel


theorem score69_4 : taggedBlock4 B69 tags69_6 = (0) := by decide +kernel


theorem score69_5 : Erdos23Certificate89H8.block5 B69 = (-1017438364150306560000000000000) := by decide +kernel


theorem score69_6 : taggedBlock6 B69 tags69_6 = (-17380563715640442240000000000000) := by decide +kernel


theorem score69_7 : taggedBlock7 B69 tags69_6 = (0) := by decide +kernel


theorem score69_8 : fastTagged15 B69 tags69_4 + 0 = (0) := by decide +kernel


theorem score69_9 : taggedBlock9 B69 tags69_6 = (-4837850747086452480000000000000) := by decide +kernel


theorem score69_10 : fastTagged21 B69 tags69_4 + 0 = (17552572301870799992260314209280) := by decide +kernel


theorem score69_11 : taggedBlock11 B69 tags69_6 = (-31499486837954541567738339840000) := by decide +kernel


theorem score69_12 : taggedBlock12 B69 tags69_6 = (6633398307711290949328416768000) := by decide +kernel


theorem score69_13 : fastTagged29 B69 tags69_3 + 0 = (7212023869770668219552216812800) := by decide +kernel


theorem score69_14 : fastTagged30 B69 tags69_4 + 0 = (-4915346693261180531164069962240) := by decide +kernel


theorem score69_15 : fastTagged31 B69 tags69_4 + 0 = (-3482845944314298751916496591360) := by decide +kernel


theorem score69_16 : taggedBlock16 B69 tags69_6 = (-16986800825844226790469154560000) := by decide +kernel


theorem score69_17 : fastTagged37 B69 tags69_3 + 0 = (-10955437207282669849706749190400) := by decide +kernel


theorem score69_18 : taggedBlock18 B69 tags69_6 = (-8967591627719155200000000000000) := by decide +kernel


theorem score69_19 : fastTagged43 B69 tags69_4 + 0 = (16241751115159953533185628651520) := by decide +kernel


theorem score69_20 : taggedBlock20 B69 tags69_6 = (32988857097419435520000000000000) := by decide +kernel


theorem score69_21 : fastTagged48 B69 tags69_3 + 0 = (-15447900659400887319498460665600) := by decide +kernel


theorem score69_22 : quadFast49 B69 tags69_2 + 0 = (-6257257268963940947130280704000) := by decide +kernel


theorem score69_23 : taggedBlock23 B69 tags69_6 = (0) := by decide +kernel


theorem score69_24 : fastTagged51 B69 tags69_2 + 0 = (2433066450717300431177372659200) := by decide +kernel


theorem score69_25 : Erdos23Certificate89H8.block25 B69 = (9476596464194458368000000000000) := by decide +kernel


theorem score69_26 : taggedBlock26 B69 tags69_6 = (0) := by decide +kernel


theorem score69_27 : Erdos23Certificate89H8.compressedBlock27 B69 = (-2546022016240053120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked69 : score (Erdos23Enumeration.matrix 8 0x410408b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B69 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B69 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B69 x y = Erdos23Certificate89H8Core.B69 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B69 symmetric Erdos23Certificate89H8Core.tags69_2  Erdos23Certificate89H8Core.tags69_3  Erdos23Certificate89H8Core.tags69_4  Erdos23Certificate89H8Core.tags69_6
    Erdos23Certificate89H8Core.tagsOK69_2 Erdos23Certificate89H8Core.labelsOK69_2 Erdos23Certificate89H8Core.tagsOK69_3 Erdos23Certificate89H8Core.labelsOK69_3 Erdos23Certificate89H8Core.tagsOK69_4 Erdos23Certificate89H8Core.labelsOK69_4 Erdos23Certificate89H8Core.tagsOK69_6 Erdos23Certificate89H8Core.labelsOK69_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score69_0, Erdos23Certificate89H8Core.score69_1, Erdos23Certificate89H8Core.score69_2, Erdos23Certificate89H8Core.score69_3, Erdos23Certificate89H8Core.score69_4, Erdos23Certificate89H8Core.score69_5, Erdos23Certificate89H8Core.score69_6, Erdos23Certificate89H8Core.score69_7, Erdos23Certificate89H8Core.score69_8, Erdos23Certificate89H8Core.score69_9, Erdos23Certificate89H8Core.score69_10, Erdos23Certificate89H8Core.score69_11, Erdos23Certificate89H8Core.score69_12, Erdos23Certificate89H8Core.score69_13, Erdos23Certificate89H8Core.score69_14, Erdos23Certificate89H8Core.score69_15, Erdos23Certificate89H8Core.score69_16, Erdos23Certificate89H8Core.score69_17, Erdos23Certificate89H8Core.score69_18, Erdos23Certificate89H8Core.score69_19, Erdos23Certificate89H8Core.score69_20, Erdos23Certificate89H8Core.score69_21, Erdos23Certificate89H8Core.score69_22, Erdos23Certificate89H8Core.score69_23, Erdos23Certificate89H8Core.score69_24, Erdos23Certificate89H8Core.score69_25, Erdos23Certificate89H8Core.score69_26, Erdos23Certificate89H8Core.score69_27]
  decide +kernel

end Erdos23Certificate89H8

