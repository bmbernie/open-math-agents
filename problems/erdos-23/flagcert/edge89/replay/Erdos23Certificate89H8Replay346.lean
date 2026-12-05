import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B346 : Matrix 8 := fromRows 8 #[198, 57, 57, 70, 134, 6, 9, 17]

def tags346_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK346_2 : checkFootprintTags B346 2 tags346_2 = true := by decide +kernel
theorem labelsOK346_2 : checkTagLabels models2 tags346_2 = true := by decide +kernel

def tags346_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (1, [0, 7, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (3, [7, 0, 4]), (1, [0, 6, 5]), (1, [0, 7, 5]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (3, [4, 1, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [4, 7, 3]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (1, [4, 7, 5]), (1, [4, 7, 6]), (0, [5, 6, 7])]
theorem tagsOK346_3 : checkFootprintTags B346 3 tags346_3 = true := by decide +kernel
theorem labelsOK346_3 : checkTagLabels models3 tags346_3 = true := by decide +kernel

def tags346_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (13, [0, 1, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (30, [0, 4, 1, 7]), (13, [0, 1, 5, 6]), (13, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (13, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (30, [0, 4, 2, 7]), (13, [0, 2, 5, 6]), (13, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (3, [7, 0, 4, 3]), (3, [6, 0, 3, 5]), (1, [0, 7, 3, 5]), (13, [0, 6, 3, 7]), (1, [0, 6, 4, 5]), (3, [7, 0, 4, 5]), (13, [0, 7, 4, 6]), (3, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (13, [1, 4, 7, 3]), (13, [1, 3, 6, 5]), (3, [1, 3, 5, 7]), (3, [3, 1, 6, 7]), (3, [1, 4, 5, 6]), (13, [1, 4, 7, 5]), (3, [4, 1, 7, 6]), (1, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (13, [2, 4, 7, 3]), (13, [2, 3, 6, 5]), (3, [2, 3, 5, 7]), (3, [3, 2, 6, 7]), (3, [2, 4, 5, 6]), (13, [2, 4, 7, 5]), (3, [4, 2, 7, 6]), (1, [2, 5, 6, 7]), (1, [3, 6, 4, 5]), (1, [4, 7, 3, 5]), (12, [3, 4, 7, 6]), (1, [3, 6, 5, 7]), (1, [4, 7, 5, 6])]
theorem tagsOK346_4 : checkFootprintTags B346 4 tags346_4 = true := by decide +kernel
theorem labelsOK346_4 : checkTagLabels models4 tags346_4 = true := by decide +kernel

def tags346_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (3576, [0, 4, 3, 1, 2, 7]), (3576, [0, 3, 5, 1, 2, 6]), (3302, [1, 2, 0, 7, 3, 5]), (1246, [0, 3, 1, 2, 6, 7]), (3302, [1, 2, 0, 6, 4, 5]), (3576, [0, 4, 5, 1, 2, 7]), (1246, [0, 4, 1, 2, 7, 6]), (1118, [0, 5, 1, 2, 6, 7]), (1118, [1, 6, 0, 3, 4, 5]), (1118, [1, 7, 0, 4, 3, 5]), (3448, [0, 3, 4, 1, 7, 6]), (1197, [0, 1, 3, 6, 5, 7]), (1197, [0, 1, 4, 7, 5, 6]), (1118, [2, 6, 0, 3, 4, 5]), (1118, [2, 7, 0, 4, 3, 5]), (3448, [0, 3, 4, 2, 7, 6]), (1197, [0, 2, 3, 6, 5, 7]), (1197, [0, 2, 4, 7, 5, 6]), (86, [6, 7, 0, 4, 3, 5]), (3302, [1, 2, 3, 6, 4, 5]), (3302, [1, 2, 4, 7, 3, 5]), (1182, [3, 4, 1, 2, 7, 6]), (94, [3, 5, 1, 2, 6, 7]), (94, [4, 5, 1, 2, 7, 6]), (1187, [1, 3, 4, 7, 6, 5]), (1187, [2, 3, 4, 7, 6, 5])]
theorem tagsOK346_6 : checkFootprintTags B346 6 tags346_6 = true := by decide +kernel
theorem labelsOK346_6 : checkTagLabels models6 tags346_6 = true := by decide +kernel


theorem score346_0 : Erdos23Certificate89H8.block0 B346 = (-47540796594370168320000000000000) := by decide +kernel


theorem score346_1 : fastTagged1 B346 tags346_4 + 0 = (-1252507755860888967700682526720) := by decide +kernel


theorem score346_2 : Erdos23Certificate89H8.independentPairScore B346 + (tg3 B346 tags346_6 + 0) = (0) := by decide +kernel


theorem score346_3 : fastTagged4 B346 tags346_4 + 0 = (1432131883235796987951458653440) := by decide +kernel


theorem score346_4 : taggedBlock4 B346 tags346_6 = (8142753093374030710270019328000) := by decide +kernel


theorem score346_5 : Erdos23Certificate89H8.block5 B346 = (-2594485437416167680000000000000) := by decide +kernel


theorem score346_6 : taggedBlock6 B346 tags346_6 = (45392045297786447324244719616000) := by decide +kernel


theorem score346_7 : taggedBlock7 B346 tags346_6 = (0) := by decide +kernel


theorem score346_8 : fastTagged15 B346 tags346_4 + 0 = (-20615747932575202594431110549760) := by decide +kernel


theorem score346_9 : taggedBlock9 B346 tags346_6 = (37070525864273489280000000000000) := by decide +kernel


theorem score346_10 : fastTagged21 B346 tags346_4 + 0 = (-13692444908338905498299995752960) := by decide +kernel


theorem score346_11 : taggedBlock11 B346 tags346_6 = (-711631633030940160000000000000) := by decide +kernel


theorem score346_12 : taggedBlock12 B346 tags346_6 = (38732095335391920000000000000000) := by decide +kernel


theorem score346_13 : fastTagged29 B346 tags346_3 + 0 = (-1701302288185358193164590252800) := by decide +kernel


theorem score346_14 : fastTagged30 B346 tags346_4 + 0 = (4734546064370972600654628426240) := by decide +kernel


theorem score346_15 : fastTagged31 B346 tags346_4 + 0 = (-5747504472670596116147966745600) := by decide +kernel


theorem score346_16 : taggedBlock16 B346 tags346_6 = (-194812387828248960000000000000) := by decide +kernel


theorem score346_17 : fastTagged37 B346 tags346_3 + 0 = (-19751431085961328916667192441600) := by decide +kernel


theorem score346_18 : taggedBlock18 B346 tags346_6 = (12050428697172391680000000000000) := by decide +kernel


theorem score346_19 : fastTagged43 B346 tags346_4 + 0 = (-6404577768721277804399806517760) := by decide +kernel


theorem score346_20 : taggedBlock20 B346 tags346_6 = (-8625804181402826880000000000000) := by decide +kernel


theorem score346_21 : fastTagged48 B346 tags346_3 + 0 = (4130690023982879678638610092800) := by decide +kernel


theorem score346_22 : fastTagged49 B346 tags346_2 + 0 = (-464928279308103514161446496000) := by decide +kernel


theorem score346_23 : taggedBlock23 B346 tags346_6 = (-3572127839244222720000000000000) := by decide +kernel


theorem score346_24 : fastTagged51 B346 tags346_2 + 0 = (-4003131004646675193445427366400) := by decide +kernel


theorem score346_25 : Erdos23Certificate89H8.block25 B346 = (-15395836943399020416000000000000) := by decide +kernel


theorem score346_26 : taggedBlock26 B346 tags346_6 = (0) := by decide +kernel


theorem score346_27 : Erdos23Certificate89H8.compressedBlock27 B346 = (463669917941926080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked346 : score (Erdos23Enumeration.matrix 8 0x22499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B346 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B346 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B346 x y = Erdos23Certificate89H8Core.B346 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B346 symmetric Erdos23Certificate89H8Core.tags346_2  Erdos23Certificate89H8Core.tags346_3  Erdos23Certificate89H8Core.tags346_4  Erdos23Certificate89H8Core.tags346_6
    Erdos23Certificate89H8Core.tagsOK346_2 Erdos23Certificate89H8Core.labelsOK346_2 Erdos23Certificate89H8Core.tagsOK346_3 Erdos23Certificate89H8Core.labelsOK346_3 Erdos23Certificate89H8Core.tagsOK346_4 Erdos23Certificate89H8Core.labelsOK346_4 Erdos23Certificate89H8Core.tagsOK346_6 Erdos23Certificate89H8Core.labelsOK346_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score346_0, Erdos23Certificate89H8Core.score346_1, Erdos23Certificate89H8Core.score346_2, Erdos23Certificate89H8Core.score346_3, Erdos23Certificate89H8Core.score346_4, Erdos23Certificate89H8Core.score346_5, Erdos23Certificate89H8Core.score346_6, Erdos23Certificate89H8Core.score346_7, Erdos23Certificate89H8Core.score346_8, Erdos23Certificate89H8Core.score346_9, Erdos23Certificate89H8Core.score346_10, Erdos23Certificate89H8Core.score346_11, Erdos23Certificate89H8Core.score346_12, Erdos23Certificate89H8Core.score346_13, Erdos23Certificate89H8Core.score346_14, Erdos23Certificate89H8Core.score346_15, Erdos23Certificate89H8Core.score346_16, Erdos23Certificate89H8Core.score346_17, Erdos23Certificate89H8Core.score346_18, Erdos23Certificate89H8Core.score346_19, Erdos23Certificate89H8Core.score346_20, Erdos23Certificate89H8Core.score346_21, Erdos23Certificate89H8Core.score346_22, Erdos23Certificate89H8Core.score346_23, Erdos23Certificate89H8Core.score346_24, Erdos23Certificate89H8Core.score346_25, Erdos23Certificate89H8Core.score346_26, Erdos23Certificate89H8Core.score346_27]
  decide +kernel

end Erdos23Certificate89H8
