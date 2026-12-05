import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B375 : Matrix 8 := fromRows 8 #[102, 153, 25, 38, 70, 137, 145, 98]

def tags375_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK375_2 : checkFootprintTags B375 2 tags375_2 = true := by decide +kernel
theorem labelsOK375_2 : checkTagLabels models2 tags375_2 = true := by decide +kernel

def tags375_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (3, [5, 0, 7]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (3, [1, 4, 7]), (0, [1, 5, 6]), (3, [7, 1, 5]), (3, [7, 1, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (1, [6, 7, 2]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (1, [6, 7, 3]), (1, [4, 6, 5]), (1, [5, 7, 4]), (3, [6, 4, 7]), (3, [7, 5, 6])]
theorem tagsOK375_3 : checkFootprintTags B375 3 tags375_3 = true := by decide +kernel
theorem labelsOK375_3 : checkTagLabels models3 tags375_3 = true := by decide +kernel

def tags375_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (11, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (30, [0, 7, 1, 5]), (30, [0, 7, 1, 6]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (13, [0, 6, 7, 2]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (11, [5, 0, 3, 7]), (3, [6, 0, 7, 3]), (13, [0, 6, 4, 5]), (3, [5, 0, 7, 4]), (11, [6, 0, 4, 7]), (30, [0, 7, 5, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (3, [7, 1, 5, 2]), (3, [7, 1, 6, 2]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (11, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (30, [1, 5, 3, 7]), (13, [1, 7, 6, 3]), (3, [4, 1, 6, 5]), (13, [1, 7, 5, 4]), (30, [1, 6, 4, 7]), (11, [7, 1, 5, 6]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (13, [3, 5, 7, 2]), (12, [2, 6, 7, 3]), (3, [4, 2, 6, 5]), (12, [2, 5, 7, 4]), (13, [4, 6, 7, 2]), (3, [7, 5, 6, 2]), (12, [3, 4, 6, 5]), (3, [5, 3, 7, 4]), (3, [6, 4, 7, 3]), (13, [5, 7, 6, 3]), (13, [6, 7, 5, 4])]
theorem tagsOK375_4 : checkFootprintTags B375 4 tags375_4 = true := by decide +kernel
theorem labelsOK375_4 : checkTagLabels models4 tags375_4 = true := by decide +kernel

def tags375_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (1246, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (3576, [0, 3, 7, 1, 5, 2]), (3448, [0, 3, 7, 1, 6, 2]), (1246, [0, 4, 1, 2, 6, 5]), (3448, [0, 4, 7, 1, 5, 2]), (3576, [0, 4, 7, 1, 6, 2]), (1246, [0, 7, 1, 5, 6, 2]), (3448, [0, 3, 4, 1, 6, 5]), (1246, [1, 5, 0, 3, 7, 4]), (1246, [1, 6, 0, 4, 7, 3]), (3576, [0, 7, 3, 1, 5, 6]), (3576, [0, 7, 4, 1, 6, 5]), (3448, [0, 3, 4, 2, 6, 5]), (1182, [2, 5, 0, 3, 7, 4]), (1182, [2, 6, 0, 4, 7, 3]), (3448, [0, 3, 7, 5, 6, 2]), (3448, [0, 4, 7, 6, 5, 2]), (1182, [5, 6, 0, 7, 4, 3]), (1182, [3, 4, 1, 2, 6, 5]), (3448, [1, 2, 5, 3, 7, 4]), (3448, [1, 2, 6, 4, 7, 3]), (1182, [3, 7, 1, 5, 6, 2]), (1182, [4, 7, 1, 6, 5, 2]), (3448, [1, 5, 6, 7, 4, 3]), (3440, [2, 5, 6, 7, 4, 3])]
theorem tagsOK375_6 : checkFootprintTags B375 6 tags375_6 = true := by decide +kernel
theorem labelsOK375_6 : checkTagLabels models6 tags375_6 = true := by decide +kernel


theorem score375_0 : Erdos23Certificate89H8.block0 B375 = (-60412853434001080320000000000000) := by decide +kernel


theorem score375_1 : fastTagged1 B375 tags375_4 + 0 = (725244858068386845896084125440) := by decide +kernel


theorem score375_2 : Erdos23Certificate89H8.independentPairScore B375 + (tg3 B375 tags375_6 + 0) = (0) := by decide +kernel


theorem score375_3 : fastTagged4 B375 tags375_4 + 0 = (-418540603343479201057448828160) := by decide +kernel


theorem score375_4 : taggedBlock4 B375 tags375_6 = (-53905697627656769095416082560000) := by decide +kernel


theorem score375_5 : Erdos23Certificate89H8.block5 B375 = (-2195117107562776320000000000000) := by decide +kernel


theorem score375_6 : taggedBlock6 B375 tags375_6 = (190029737405153825304314466816000) := by decide +kernel


theorem score375_7 : taggedBlock7 B375 tags375_6 = (276308506471928397016822272000) := by decide +kernel


theorem score375_8 : fastTagged15 B375 tags375_4 + 0 = (-20322379894432696486168378049280) := by decide +kernel


theorem score375_9 : taggedBlock9 B375 tags375_6 = (0) := by decide +kernel


theorem score375_10 : fastTagged21 B375 tags375_4 + 0 = (17374178226253941369684254453760) := by decide +kernel


theorem score375_11 : taggedBlock11 B375 tags375_6 = (2227869536730647040000000000000) := by decide +kernel


theorem score375_12 : taggedBlock12 B375 tags375_6 = (0) := by decide +kernel


theorem score375_13 : fastTagged29 B375 tags375_3 + 0 = (1148440916270636758081491379200) := by decide +kernel


theorem score375_14 : fastTagged30 B375 tags375_4 + 0 = (0) := by decide +kernel


theorem score375_15 : fastTagged31 B375 tags375_4 + 0 = (2549849841638241138160835489280) := by decide +kernel


theorem score375_16 : taggedBlock16 B375 tags375_6 = (286495711054439040000000000000) := by decide +kernel


theorem score375_17 : fastTagged37 B375 tags375_3 + 0 = (-10841939791601472792165888576000) := by decide +kernel


theorem score375_18 : taggedBlock18 B375 tags375_6 = (0) := by decide +kernel


theorem score375_19 : fastTagged43 B375 tags375_4 + 0 = (-43114866338374261864251324549120) := by decide +kernel


theorem score375_20 : taggedBlock20 B375 tags375_6 = (0) := by decide +kernel


theorem score375_21 : fastTagged48 B375 tags375_3 + 0 = (6261181485002289339446307801600) := by decide +kernel


theorem score375_22 : fastTagged49 B375 tags375_2 + 0 = (-21732902839280138635550082816000) := by decide +kernel


theorem score375_23 : taggedBlock23 B375 tags375_6 = (0) := by decide +kernel


theorem score375_24 : fastTagged51 B375 tags375_2 + 0 = (532800109986680091730054003200) := by decide +kernel


theorem score375_25 : Erdos23Certificate89H8.block25 B375 = (-26738543168441153280000000000000) := by decide +kernel


theorem score375_26 : taggedBlock26 B375 tags375_6 = (0) := by decide +kernel


theorem score375_27 : Erdos23Certificate89H8.compressedBlock27 B375 = (0) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked375 : score (Erdos23Enumeration.matrix 8 0xc48a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B375 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B375 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B375 x y = Erdos23Certificate89H8Core.B375 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B375 symmetric Erdos23Certificate89H8Core.tags375_2  Erdos23Certificate89H8Core.tags375_3  Erdos23Certificate89H8Core.tags375_4  Erdos23Certificate89H8Core.tags375_6
    Erdos23Certificate89H8Core.tagsOK375_2 Erdos23Certificate89H8Core.labelsOK375_2 Erdos23Certificate89H8Core.tagsOK375_3 Erdos23Certificate89H8Core.labelsOK375_3 Erdos23Certificate89H8Core.tagsOK375_4 Erdos23Certificate89H8Core.labelsOK375_4 Erdos23Certificate89H8Core.tagsOK375_6 Erdos23Certificate89H8Core.labelsOK375_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score375_0, Erdos23Certificate89H8Core.score375_1, Erdos23Certificate89H8Core.score375_2, Erdos23Certificate89H8Core.score375_3, Erdos23Certificate89H8Core.score375_4, Erdos23Certificate89H8Core.score375_5, Erdos23Certificate89H8Core.score375_6, Erdos23Certificate89H8Core.score375_7, Erdos23Certificate89H8Core.score375_8, Erdos23Certificate89H8Core.score375_9, Erdos23Certificate89H8Core.score375_10, Erdos23Certificate89H8Core.score375_11, Erdos23Certificate89H8Core.score375_12, Erdos23Certificate89H8Core.score375_13, Erdos23Certificate89H8Core.score375_14, Erdos23Certificate89H8Core.score375_15, Erdos23Certificate89H8Core.score375_16, Erdos23Certificate89H8Core.score375_17, Erdos23Certificate89H8Core.score375_18, Erdos23Certificate89H8Core.score375_19, Erdos23Certificate89H8Core.score375_20, Erdos23Certificate89H8Core.score375_21, Erdos23Certificate89H8Core.score375_22, Erdos23Certificate89H8Core.score375_23, Erdos23Certificate89H8Core.score375_24, Erdos23Certificate89H8Core.score375_25, Erdos23Certificate89H8Core.score375_26, Erdos23Certificate89H8Core.score375_27]
  decide +kernel

end Erdos23Certificate89H8
