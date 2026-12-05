import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B154 : Matrix 8 := fromRows 8 #[6, 233, 49, 18, 12, 6, 2, 2]

def tags154_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK154_2 : checkFootprintTags B154 2 tags154_2 = true := by decide +kernel
theorem labelsOK154_2 : checkTagLabels models2 tags154_2 = true := by decide +kernel

def tags154_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (1, [1, 6, 2]), (1, [1, 7, 2]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (1, [1, 7, 4]), (3, [1, 5, 6]), (3, [1, 5, 7]), (3, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK154_3 : checkFootprintTags B154 3 tags154_3 = true := by decide +kernel
theorem labelsOK154_3 : checkTagLabels models3 tags154_3 = true := by decide +kernel

def tags154_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (13, [0, 1, 6, 2]), (13, [0, 1, 7, 2]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (3, [1, 0, 7, 4]), (11, [1, 0, 5, 6]), (11, [1, 0, 5, 7]), (11, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (1, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (3, [1, 3, 6, 2]), (3, [1, 3, 7, 2]), (13, [2, 5, 1, 4]), (12, [1, 2, 4, 6]), (12, [1, 2, 4, 7]), (13, [1, 5, 2, 6]), (13, [1, 5, 2, 7]), (3, [1, 6, 7, 2]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (13, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (11, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (3, [1, 5, 6, 4]), (3, [1, 5, 7, 4]), (3, [1, 6, 7, 4]), (11, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [2, 5, 3, 6]), (1, [2, 5, 3, 7]), (0, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK154_4 : checkFootprintTags B154 4 tags154_4 = true := by decide +kernel
theorem labelsOK154_4 : checkTagLabels models4 tags154_4 = true := by decide +kernel

def tags154_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [1, 2, 4, 3, 0, 6]), (1260, [1, 2, 4, 3, 0, 7]), (1118, [1, 2, 0, 5, 3, 6]), (1118, [1, 2, 0, 5, 3, 7]), (1101, [1, 0, 2, 3, 6, 7]), (1182, [1, 2, 0, 5, 4, 6]), (1182, [1, 2, 0, 5, 4, 7]), (1110, [1, 2, 0, 4, 6, 7]), (1118, [1, 2, 0, 5, 6, 7]), (1101, [1, 3, 4, 0, 5, 6]), (1101, [1, 3, 4, 0, 5, 7]), (1101, [1, 3, 4, 0, 6, 7]), (1099, [1, 0, 3, 5, 6, 7]), (75, [1, 0, 5, 6, 7, 4]), (77, [2, 4, 3, 0, 5, 6]), (77, [2, 4, 3, 0, 5, 7]), (13, [2, 4, 3, 0, 6, 7]), (3, [2, 0, 5, 3, 6, 7]), (11, [2, 0, 4, 5, 6, 7]), (1, [3, 4, 0, 5, 6, 7]), (1260, [1, 2, 4, 3, 5, 6]), (1260, [1, 2, 4, 3, 5, 7]), (1110, [1, 4, 3, 2, 6, 7]), (1101, [1, 5, 2, 3, 6, 7]), (1110, [1, 2, 5, 4, 6, 7]), (1101, [1, 3, 4, 5, 6, 7]), (13, [2, 4, 3, 5, 6, 7])]
theorem tagsOK154_6 : checkFootprintTags B154 6 tags154_6 = true := by decide +kernel
theorem labelsOK154_6 : checkTagLabels models6 tags154_6 = true := by decide +kernel


theorem score154_0 : Erdos23Certificate89H8.block0 B154 = (-8924626075477432320000000000000) := by decide +kernel


theorem score154_1 : fastTagged1 B154 tags154_4 + 0 = (6716663069598192782441863342080) := by decide +kernel


theorem score154_2 : Erdos23Certificate89H8.independentPairScore B154 + (tg3 B154 tags154_6 + 0) = (0) := by decide +kernel


theorem score154_3 : fastTagged4 B154 tags154_4 + 0 = (-1113871884918546306261671497920) := by decide +kernel


theorem score154_4 : taggedBlock4 B154 tags154_6 = (0) := by decide +kernel


theorem score154_5 : Erdos23Certificate89H8.block5 B154 = (128368391738590080000000000000) := by decide +kernel


theorem score154_6 : taggedBlock6 B154 tags154_6 = (-13848143794554041280000000000000) := by decide +kernel


theorem score154_7 : taggedBlock7 B154 tags154_6 = (0) := by decide +kernel


theorem score154_8 : fastTagged15 B154 tags154_4 + 0 = (-10224325206636155757859046077440) := by decide +kernel


theorem score154_9 : taggedBlock9 B154 tags154_6 = (3589912760459034240000000000000) := by decide +kernel


theorem score154_10 : fastTagged21 B154 tags154_4 + 0 = (4902587906488399776026050928640) := by decide +kernel


theorem score154_11 : taggedBlock11 B154 tags154_6 = (-29453756720660395200000000000000) := by decide +kernel


theorem score154_12 : taggedBlock12 B154 tags154_6 = (0) := by decide +kernel


theorem score154_13 : memoGram29 B154 tags154_3 + 0 = (2804860515903464809415686723200) := by decide +kernel


theorem score154_14 : fastTagged30 B154 tags154_4 + 0 = (4507647035489073940228089937920) := by decide +kernel


theorem score154_15 : fastTagged31 B154 tags154_4 + 0 = (-106220518129395647608244570880) := by decide +kernel


theorem score154_16 : taggedBlock16 B154 tags154_6 = (-1068239847026278080000000000000) := by decide +kernel


theorem score154_17 : memoGram37 B154 tags154_3 + 0 = (19314267458890983838904017296000) := by decide +kernel


theorem score154_18 : taggedBlock18 B154 tags154_6 = (-19200319202184341760000000000000) := by decide +kernel


theorem score154_19 : fastTagged43 B154 tags154_4 + 0 = (3924343412298202665508238557440) := by decide +kernel


theorem score154_20 : taggedBlock20 B154 tags154_6 = (19063733355098974080000000000000) := by decide +kernel


theorem score154_21 : memoGram48 B154 tags154_3 + 0 = (6866232652245250248825878371200) := by decide +kernel


theorem score154_22 : quadFast49 B154 tags154_2 + 0 = (4133528815492926064144835136000) := by decide +kernel


theorem score154_23 : taggedBlock23 B154 tags154_6 = (-4082431816279111680000000000000) := by decide +kernel


theorem score154_24 : memoGram51 B154 tags154_2 + 0 = (-3609749059924206589517267078400) := by decide +kernel


theorem score154_25 : Erdos23Certificate89H8.block25 B154 = (20228694608093811840000000000000) := by decide +kernel


theorem score154_26 : taggedBlock26 B154 tags154_6 = (-7274296909351200960000000000000) := by decide +kernel


theorem score154_27 : Erdos23Certificate89H8.compressedBlock27 B154 = (2592176723771120640000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked154 : score (Erdos23Enumeration.matrix 8 0x411b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B154 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B154 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B154 x y = Erdos23Certificate89H8Core.B154 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B154 symmetric Erdos23Certificate89H8Core.tags154_2  Erdos23Certificate89H8Core.tags154_3  Erdos23Certificate89H8Core.tags154_4  Erdos23Certificate89H8Core.tags154_6
    Erdos23Certificate89H8Core.tagsOK154_2 Erdos23Certificate89H8Core.labelsOK154_2 Erdos23Certificate89H8Core.tagsOK154_3 Erdos23Certificate89H8Core.labelsOK154_3 Erdos23Certificate89H8Core.tagsOK154_4 Erdos23Certificate89H8Core.labelsOK154_4 Erdos23Certificate89H8Core.tagsOK154_6 Erdos23Certificate89H8Core.labelsOK154_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score154_0, Erdos23Certificate89H8Core.score154_1, Erdos23Certificate89H8Core.score154_2, Erdos23Certificate89H8Core.score154_3, Erdos23Certificate89H8Core.score154_4, Erdos23Certificate89H8Core.score154_5, Erdos23Certificate89H8Core.score154_6, Erdos23Certificate89H8Core.score154_7, Erdos23Certificate89H8Core.score154_8, Erdos23Certificate89H8Core.score154_9, Erdos23Certificate89H8Core.score154_10, Erdos23Certificate89H8Core.score154_11, Erdos23Certificate89H8Core.score154_12, Erdos23Certificate89H8Core.score154_13, Erdos23Certificate89H8Core.score154_14, Erdos23Certificate89H8Core.score154_15, Erdos23Certificate89H8Core.score154_16, Erdos23Certificate89H8Core.score154_17, Erdos23Certificate89H8Core.score154_18, Erdos23Certificate89H8Core.score154_19, Erdos23Certificate89H8Core.score154_20, Erdos23Certificate89H8Core.score154_21, Erdos23Certificate89H8Core.score154_22, Erdos23Certificate89H8Core.score154_23, Erdos23Certificate89H8Core.score154_24, Erdos23Certificate89H8Core.score154_25, Erdos23Certificate89H8Core.score154_26, Erdos23Certificate89H8Core.score154_27]
  decide +kernel

end Erdos23Certificate89H8

