import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B18 : Matrix 8 := fromRows 8 #[50, 65, 8, 4, 129, 1, 2, 16]

def tags18_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK18_2 : checkFootprintTags B18 2 tags18_2 = true := by decide +kernel
theorem labelsOK18_2 : checkTagLabels models2 tags18_2 = true := by decide +kernel

def tags18_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (0, [0, 2, 6]), (0, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (3, [4, 0, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (0, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [4, 7, 1]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (1, [4, 7, 2]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [4, 7, 3]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [4, 7, 5]), (1, [4, 7, 6]), (0, [5, 6, 7])]
theorem tagsOK18_3 : checkFootprintTags B18 3 tags18_3 = true := by decide +kernel
theorem labelsOK18_3 : checkTagLabels models3 tags18_3 = true := by decide +kernel

def tags18_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (3, [1, 0, 6, 2]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (3, [1, 0, 6, 3]), (1, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (13, [0, 4, 7, 1]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (1, [2, 3, 0, 6]), (1, [2, 3, 0, 7]), (3, [0, 4, 5, 2]), (1, [0, 4, 2, 6]), (3, [4, 0, 7, 2]), (1, [0, 5, 2, 6]), (1, [0, 5, 2, 7]), (0, [0, 2, 6, 7]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (3, [4, 0, 7, 3]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (13, [0, 4, 7, 5]), (3, [4, 0, 7, 6]), (1, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (12, [1, 2, 3, 6]), (1, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (1, [4, 7, 1, 2]), (1, [1, 6, 2, 5]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (0, [1, 3, 4, 5]), (1, [1, 6, 3, 4]), (1, [4, 7, 1, 3]), (1, [1, 6, 3, 5]), (0, [1, 3, 5, 7]), (1, [1, 6, 3, 7]), (1, [1, 6, 4, 5]), (1, [4, 7, 1, 5]), (12, [1, 4, 7, 6]), (1, [1, 6, 5, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (12, [2, 4, 7, 3]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (1, [4, 7, 2, 5]), (1, [4, 7, 2, 6]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (1, [4, 7, 3, 5]), (1, [4, 7, 3, 6]), (0, [3, 5, 6, 7]), (1, [4, 7, 5, 6])]
theorem tagsOK18_4 : checkFootprintTags B18 4 tags18_4 = true := by decide +kernel
theorem labelsOK18_4 : checkTagLabels models4 tags18_4 = true := by decide +kernel

def tags18_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1185, [0, 1, 2, 3, 6, 4]), (1185, [0, 4, 2, 3, 7, 1]), (1185, [0, 1, 2, 3, 6, 5]), (76, [0, 2, 3, 1, 5, 7]), (76, [1, 2, 3, 0, 6, 7]), (77, [0, 1, 6, 4, 5, 2]), (77, [0, 4, 7, 1, 5, 2]), (86, [1, 4, 0, 7, 6, 2]), (13, [0, 1, 6, 5, 2, 7]), (77, [0, 1, 6, 4, 5, 3]), (77, [0, 4, 7, 1, 5, 3]), (86, [1, 4, 0, 7, 6, 3]), (13, [0, 1, 6, 5, 3, 7]), (1187, [0, 1, 4, 7, 6, 5]), (76, [0, 2, 3, 4, 5, 6]), (1185, [0, 4, 2, 3, 7, 5]), (76, [4, 2, 3, 0, 7, 6]), (12, [0, 2, 3, 5, 6, 7]), (13, [0, 4, 7, 5, 2, 6]), (13, [0, 4, 7, 5, 3, 6]), (12, [1, 2, 3, 6, 4, 5]), (12, [2, 4, 7, 3, 1, 5]), (1184, [1, 2, 4, 7, 3, 6]), (12, [1, 2, 3, 6, 5, 7]), (12, [1, 4, 7, 6, 2, 5]), (12, [1, 4, 7, 6, 3, 5]), (12, [2, 4, 7, 3, 5, 6])]
theorem tagsOK18_6 : checkFootprintTags B18 6 tags18_6 = true := by decide +kernel
theorem labelsOK18_6 : checkTagLabels models6 tags18_6 = true := by decide +kernel


theorem score18_0 : Erdos23Certificate89H8.block0 B18 = (29691544443415303680000000000000) := by decide +kernel


theorem score18_1 : fastTagged1 B18 tags18_4 + 0 = (15627474774976329038582256792960) := by decide +kernel


theorem score18_2 : Erdos23Certificate89H8.independentPairScore B18 + (tg3 B18 tags18_6 + 0) = (16630449079950135318015322272000) := by decide +kernel


theorem score18_3 : fastTagged4 B18 tags18_4 + 0 = (-2083358490089789087985848881920) := by decide +kernel


theorem score18_4 : taggedBlock4 B18 tags18_6 = (0) := by decide +kernel


theorem score18_5 : Erdos23Certificate89H8.block5 B18 = (-370842020578149120000000000000) := by decide +kernel


theorem score18_6 : taggedBlock6 B18 tags18_6 = (-39826926009879909431641830720000) := by decide +kernel


theorem score18_7 : taggedBlock7 B18 tags18_6 = (0) := by decide +kernel


theorem score18_8 : fastTagged15 B18 tags18_4 + 0 = (0) := by decide +kernel


theorem score18_9 : taggedBlock9 B18 tags18_6 = (-7273093639103994240000000000000) := by decide +kernel


theorem score18_10 : fastTagged21 B18 tags18_4 + 0 = (4441077229454503694051998464000) := by decide +kernel


theorem score18_11 : taggedBlock11 B18 tags18_6 = (0) := by decide +kernel


theorem score18_12 : taggedBlock12 B18 tags18_6 = (0) := by decide +kernel


theorem score18_13 : fastTagged29 B18 tags18_3 + 0 = (1859873147990018167338403948800) := by decide +kernel


theorem score18_14 : fastTagged30 B18 tags18_4 + 0 = (-8620053162814750386190170124800) := by decide +kernel


theorem score18_15 : fastTagged31 B18 tags18_4 + 0 = (3330108964935854516963047315200) := by decide +kernel


theorem score18_16 : taggedBlock16 B18 tags18_6 = (-3547525496971589580096397440000) := by decide +kernel


theorem score18_17 : fastTagged37 B18 tags18_3 + 0 = (-3804252165605554210169364758400) := by decide +kernel


theorem score18_18 : taggedBlock18 B18 tags18_6 = (5063889465232456320000000000000) := by decide +kernel


theorem score18_19 : fastTagged43 B18 tags18_4 + 0 = (17712810120458063775387979768320) := by decide +kernel


theorem score18_20 : taggedBlock20 B18 tags18_6 = (-21023772543634291200000000000000) := by decide +kernel


theorem score18_21 : fastTagged48 B18 tags18_3 + 0 = (-7604487526801301463050066851200) := by decide +kernel


theorem score18_22 : fastTagged49 B18 tags18_2 + 0 = (-4125986364889257677235393120000) := by decide +kernel


theorem score18_23 : taggedBlock23 B18 tags18_6 = (0) := by decide +kernel


theorem score18_24 : fastTagged51 B18 tags18_2 + 0 = (1002698916510837633463243929600) := by decide +kernel


theorem score18_25 : Erdos23Certificate89H8.block25 B18 = (-870502436401973760000000000000) := by decide +kernel


theorem score18_26 : taggedBlock26 B18 tags18_6 = (0) := by decide +kernel


theorem score18_27 : Erdos23Certificate89H8.compressedBlock27 B18 = (3668819897157972480000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked18 : score (Erdos23Enumeration.matrix 8 0x2010461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B18 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B18 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B18 x y = Erdos23Certificate89H8Core.B18 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B18 symmetric Erdos23Certificate89H8Core.tags18_2  Erdos23Certificate89H8Core.tags18_3  Erdos23Certificate89H8Core.tags18_4  Erdos23Certificate89H8Core.tags18_6
    Erdos23Certificate89H8Core.tagsOK18_2 Erdos23Certificate89H8Core.labelsOK18_2 Erdos23Certificate89H8Core.tagsOK18_3 Erdos23Certificate89H8Core.labelsOK18_3 Erdos23Certificate89H8Core.tagsOK18_4 Erdos23Certificate89H8Core.labelsOK18_4 Erdos23Certificate89H8Core.tagsOK18_6 Erdos23Certificate89H8Core.labelsOK18_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score18_0, Erdos23Certificate89H8Core.score18_1, Erdos23Certificate89H8Core.score18_2, Erdos23Certificate89H8Core.score18_3, Erdos23Certificate89H8Core.score18_4, Erdos23Certificate89H8Core.score18_5, Erdos23Certificate89H8Core.score18_6, Erdos23Certificate89H8Core.score18_7, Erdos23Certificate89H8Core.score18_8, Erdos23Certificate89H8Core.score18_9, Erdos23Certificate89H8Core.score18_10, Erdos23Certificate89H8Core.score18_11, Erdos23Certificate89H8Core.score18_12, Erdos23Certificate89H8Core.score18_13, Erdos23Certificate89H8Core.score18_14, Erdos23Certificate89H8Core.score18_15, Erdos23Certificate89H8Core.score18_16, Erdos23Certificate89H8Core.score18_17, Erdos23Certificate89H8Core.score18_18, Erdos23Certificate89H8Core.score18_19, Erdos23Certificate89H8Core.score18_20, Erdos23Certificate89H8Core.score18_21, Erdos23Certificate89H8Core.score18_22, Erdos23Certificate89H8Core.score18_23, Erdos23Certificate89H8Core.score18_24, Erdos23Certificate89H8Core.score18_25, Erdos23Certificate89H8Core.score18_26, Erdos23Certificate89H8Core.score18_27]
  decide +kernel

end Erdos23Certificate89H8
