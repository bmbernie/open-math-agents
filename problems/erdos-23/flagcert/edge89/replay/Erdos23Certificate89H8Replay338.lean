import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B338 : Matrix 8 := fromRows 8 #[6, 249, 121, 6, 6, 6, 6, 2]

def tags338_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK338_2 : checkFootprintTags B338 2 tags338_2 = true := by decide +kernel
theorem labelsOK338_2 : checkTagLabels models2 tags338_2 = true := by decide +kernel

def tags338_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (3, [6, 1, 2]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (3, [1, 4, 7]), (3, [1, 5, 6]), (3, [1, 5, 7]), (3, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK338_3 : checkFootprintTags B338 3 tags338_3 = true := by decide +kernel
theorem labelsOK338_3 : checkTagLabels models3 tags338_3 = true := by decide +kernel

def tags338_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (11, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (11, [1, 0, 5, 7]), (11, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (3, [2, 0, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (30, [1, 2, 3, 6]), (13, [1, 3, 2, 7]), (30, [1, 2, 4, 5]), (30, [1, 2, 4, 6]), (13, [1, 4, 2, 7]), (30, [1, 2, 5, 6]), (13, [1, 5, 2, 7]), (13, [1, 6, 2, 7]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (11, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (11, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (11, [1, 4, 5, 7]), (11, [1, 4, 6, 7]), (11, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (11, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (3, [2, 3, 6, 7]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK338_4 : checkFootprintTags B338 4 tags338_4 = true := by decide +kernel
theorem labelsOK338_4 : checkTagLabels models4 tags338_4 = true := by decide +kernel

def tags338_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3294, [1, 2, 0, 3, 4, 6]), (1246, [1, 2, 0, 3, 4, 7]), (3294, [1, 2, 0, 3, 5, 6]), (1246, [1, 2, 0, 3, 5, 7]), (1246, [1, 2, 0, 3, 6, 7]), (3294, [1, 2, 0, 4, 5, 6]), (1246, [1, 2, 0, 4, 5, 7]), (1246, [1, 2, 0, 4, 6, 7]), (1246, [1, 2, 0, 5, 6, 7]), (1099, [1, 0, 3, 4, 5, 6]), (1099, [1, 0, 3, 4, 5, 7]), (1099, [1, 0, 3, 4, 6, 7]), (1099, [1, 0, 3, 5, 6, 7]), (1099, [1, 0, 4, 5, 6, 7]), (1099, [2, 0, 3, 4, 5, 6]), (75, [2, 0, 3, 4, 5, 7]), (75, [2, 0, 3, 4, 6, 7]), (75, [2, 0, 3, 5, 6, 7]), (75, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (3294, [1, 2, 3, 4, 5, 6]), (1246, [1, 2, 3, 4, 5, 7]), (1246, [1, 2, 3, 4, 6, 7]), (1246, [1, 2, 3, 5, 6, 7]), (1246, [1, 2, 4, 5, 6, 7]), (1099, [1, 3, 4, 5, 6, 7]), (75, [2, 3, 4, 5, 6, 7])]
theorem tagsOK338_6 : checkFootprintTags B338 6 tags338_6 = true := by decide +kernel
theorem labelsOK338_6 : checkTagLabels models6 tags338_6 = true := by decide +kernel


theorem score338_0 : Erdos23Certificate89H8.block0 B338 = (-34668739754739256320000000000000) := by decide +kernel


theorem score338_1 : fastTagged1 B338 tags338_4 + 0 = (0) := by decide +kernel


theorem score338_2 : Erdos23Certificate89H8.independentPairScore B338 + (tg3 B338 tags338_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score338_3 : fastTagged4 B338 tags338_4 + 0 = (36830772945391603780134629712000) := by decide +kernel


theorem score338_4 : taggedBlock4 B338 tags338_6 = (0) := by decide +kernel


theorem score338_5 : Erdos23Certificate89H8.block5 B338 = (-5560282464287443200000000000000) := by decide +kernel


theorem score338_6 : taggedBlock6 B338 tags338_6 = (0) := by decide +kernel


theorem score338_7 : taggedBlock7 B338 tags338_6 = (0) := by decide +kernel


theorem score338_8 : fastTagged15 B338 tags338_4 + 0 = (6305537415033578486665410048000) := by decide +kernel


theorem score338_9 : taggedBlock9 B338 tags338_6 = (0) := by decide +kernel


theorem score338_10 : fastTagged21 B338 tags338_4 + 0 = (14618838706706211426948901248000) := by decide +kernel


theorem score338_11 : taggedBlock11 B338 tags338_6 = (-10829432224860480000000000000000) := by decide +kernel


theorem score338_12 : taggedBlock12 B338 tags338_6 = (0) := by decide +kernel


theorem score338_13 : fastTagged29 B338 tags338_3 + 0 = (2418605939511123844977145728000) := by decide +kernel


theorem score338_14 : fastTagged30 B338 tags338_4 + 0 = (0) := by decide +kernel


theorem score338_15 : fastTagged31 B338 tags338_4 + 0 = (-28004746179025044765845149132800) := by decide +kernel


theorem score338_16 : taggedBlock16 B338 tags338_6 = (0) := by decide +kernel


theorem score338_17 : fastTagged37 B338 tags338_3 + 0 = (31859605645262953084463961024000) := by decide +kernel


theorem score338_18 : taggedBlock18 B338 tags338_6 = (12762735335463960000000000000000) := by decide +kernel


theorem score338_19 : fastTagged43 B338 tags338_4 + 0 = (32938399290666031953925559040000) := by decide +kernel


theorem score338_20 : taggedBlock20 B338 tags338_6 = (-30805185731232528000000000000000) := by decide +kernel


theorem score338_21 : fastTagged48 B338 tags338_3 + 0 = (-7934158994190748952014033344000) := by decide +kernel


theorem score338_22 : fastTagged49 B338 tags338_2 + 0 = (16341894954180767802993402240000) := by decide +kernel


theorem score338_23 : taggedBlock23 B338 tags338_6 = (0) := by decide +kernel


theorem score338_24 : fastTagged51 B338 tags338_2 + 0 = (21949826582083187390309784000000) := by decide +kernel


theorem score338_25 : Erdos23Certificate89H8.block25 B338 = (32830260209226627840000000000000) := by decide +kernel


theorem score338_26 : taggedBlock26 B338 tags338_6 = (-49125121985228889600000000000000) := by decide +kernel


theorem score338_27 : Erdos23Certificate89H8.compressedBlock27 B338 = (-41959774838017048320000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked338 : score (Erdos23Enumeration.matrix 8 0x4319b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B338 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B338 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B338 x y = Erdos23Certificate89H8Core.B338 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B338 symmetric Erdos23Certificate89H8Core.tags338_2  Erdos23Certificate89H8Core.tags338_3  Erdos23Certificate89H8Core.tags338_4  Erdos23Certificate89H8Core.tags338_6
    Erdos23Certificate89H8Core.tagsOK338_2 Erdos23Certificate89H8Core.labelsOK338_2 Erdos23Certificate89H8Core.tagsOK338_3 Erdos23Certificate89H8Core.labelsOK338_3 Erdos23Certificate89H8Core.tagsOK338_4 Erdos23Certificate89H8Core.labelsOK338_4 Erdos23Certificate89H8Core.tagsOK338_6 Erdos23Certificate89H8Core.labelsOK338_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score338_0, Erdos23Certificate89H8Core.score338_1, Erdos23Certificate89H8Core.score338_2, Erdos23Certificate89H8Core.score338_3, Erdos23Certificate89H8Core.score338_4, Erdos23Certificate89H8Core.score338_5, Erdos23Certificate89H8Core.score338_6, Erdos23Certificate89H8Core.score338_7, Erdos23Certificate89H8Core.score338_8, Erdos23Certificate89H8Core.score338_9, Erdos23Certificate89H8Core.score338_10, Erdos23Certificate89H8Core.score338_11, Erdos23Certificate89H8Core.score338_12, Erdos23Certificate89H8Core.score338_13, Erdos23Certificate89H8Core.score338_14, Erdos23Certificate89H8Core.score338_15, Erdos23Certificate89H8Core.score338_16, Erdos23Certificate89H8Core.score338_17, Erdos23Certificate89H8Core.score338_18, Erdos23Certificate89H8Core.score338_19, Erdos23Certificate89H8Core.score338_20, Erdos23Certificate89H8Core.score338_21, Erdos23Certificate89H8Core.score338_22, Erdos23Certificate89H8Core.score338_23, Erdos23Certificate89H8Core.score338_24, Erdos23Certificate89H8Core.score338_25, Erdos23Certificate89H8Core.score338_26, Erdos23Certificate89H8Core.score338_27]
  decide +kernel

end Erdos23Certificate89H8
