import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B6 : Matrix 8 := fromRows 8 #[194, 1, 8, 4, 32, 16, 1, 1]

def tags6_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK6_2 : checkFootprintTags B6 2 tags6_2 = true := by decide +kernel
theorem labelsOK6_2 : checkTagLabels models2 tags6_2 = true := by decide +kernel

def tags6_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (1, [2, 3, 0]), (0, [0, 2, 4]), (0, [0, 2, 5]), (1, [0, 6, 2]), (1, [0, 7, 2]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [0, 7, 3]), (1, [4, 5, 0]), (1, [0, 6, 4]), (1, [0, 7, 4]), (1, [0, 6, 5]), (1, [0, 7, 5]), (3, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK6_3 : checkFootprintTags B6 3 tags6_3 = true := by decide +kernel
theorem labelsOK6_3 : checkTagLabels models3 tags6_3 = true := by decide +kernel

def tags6_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (1, [0, 1, 2, 4]), (1, [0, 1, 2, 5]), (3, [0, 1, 6, 2]), (3, [0, 1, 7, 2]), (1, [0, 1, 3, 4]), (1, [0, 1, 3, 5]), (3, [0, 1, 6, 3]), (3, [0, 1, 7, 3]), (12, [0, 4, 5, 1]), (3, [0, 1, 6, 4]), (3, [0, 1, 7, 4]), (3, [0, 1, 6, 5]), (3, [0, 1, 7, 5]), (11, [0, 1, 6, 7]), (1, [2, 3, 0, 4]), (1, [2, 3, 0, 5]), (12, [0, 2, 3, 6]), (12, [0, 2, 3, 7]), (1, [4, 5, 0, 2]), (1, [0, 6, 2, 4]), (1, [0, 7, 2, 4]), (1, [0, 6, 2, 5]), (1, [0, 7, 2, 5]), (3, [0, 6, 7, 2]), (1, [4, 5, 0, 3]), (1, [0, 6, 3, 4]), (1, [0, 7, 3, 4]), (1, [0, 6, 3, 5]), (1, [0, 7, 3, 5]), (3, [0, 6, 7, 3]), (12, [0, 4, 5, 6]), (12, [0, 4, 5, 7]), (3, [0, 6, 7, 4]), (3, [0, 6, 7, 5]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (1, [4, 5, 1, 2]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (1, [4, 5, 1, 3]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (12, [2, 4, 5, 3]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (1, [4, 5, 2, 6]), (1, [4, 5, 2, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [4, 5, 3, 6]), (1, [4, 5, 3, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK6_4 : checkFootprintTags B6 4 tags6_4 = true := by decide +kernel
theorem labelsOK6_4 : checkTagLabels models4 tags6_4 = true := by decide +kernel

def tags6_6 : List (RootTag 8) := [(1184, [0, 2, 4, 5, 3, 1]), (76, [0, 2, 3, 1, 6, 4]), (76, [0, 2, 3, 1, 7, 4]), (76, [0, 2, 3, 1, 6, 5]), (76, [0, 2, 3, 1, 7, 5]), (1100, [0, 2, 3, 1, 6, 7]), (76, [0, 4, 5, 1, 6, 2]), (76, [0, 4, 5, 1, 7, 2]), (11, [0, 1, 6, 7, 2, 4]), (11, [0, 1, 6, 7, 2, 5]), (76, [0, 4, 5, 1, 6, 3]), (76, [0, 4, 5, 1, 7, 3]), (11, [0, 1, 6, 7, 3, 4]), (11, [0, 1, 6, 7, 3, 5]), (1100, [0, 4, 5, 1, 6, 7]), (1184, [0, 2, 4, 5, 3, 6]), (1184, [0, 2, 4, 5, 3, 7]), (76, [0, 2, 3, 6, 7, 4]), (76, [0, 2, 3, 6, 7, 5]), (76, [0, 4, 5, 6, 7, 2]), (76, [0, 4, 5, 6, 7, 3]), (12, [2, 4, 5, 3, 1, 6]), (12, [2, 4, 5, 3, 1, 7]), (1, [2, 3, 1, 4, 6, 7]), (1, [2, 3, 1, 5, 6, 7]), (1, [4, 5, 1, 2, 6, 7]), (1, [4, 5, 1, 3, 6, 7]), (12, [2, 4, 5, 3, 6, 7])]
theorem tagsOK6_6 : checkFootprintTags B6 6 tags6_6 = true := by decide +kernel
theorem labelsOK6_6 : checkTagLabels models6 tags6_6 = true := by decide +kernel


theorem score6_0 : Erdos23Certificate89H8.block0 B6 = (42563601283046215680000000000000) := by decide +kernel


theorem score6_1 : fastTagged1 B6 tags6_4 + 0 = (85860757762632116563196081479680) := by decide +kernel


theorem score6_2 : Erdos23Certificate89H8.independentPairScore B6 + (tg3 B6 tags6_6 + 0) = (-14802704126361677908945575936000) := by decide +kernel


theorem score6_3 : fastTagged4 B6 tags6_4 + 0 = (-13767979917559729675744391408640) := by decide +kernel


theorem score6_4 : taggedBlock4 B6 tags6_6 = (0) := by decide +kernel


theorem score6_5 : Erdos23Certificate89H8.block5 B6 = (1064982212942376960000000000000) := by decide +kernel


theorem score6_6 : taggedBlock6 B6 tags6_6 = (-5774864682273249177193537728000) := by decide +kernel


theorem score6_7 : taggedBlock7 B6 tags6_6 = (0) := by decide +kernel


theorem score6_8 : fastTagged15 B6 tags6_4 + 0 = (0) := by decide +kernel


theorem score6_9 : taggedBlock9 B6 tags6_6 = (0) := by decide +kernel


theorem score6_10 : fastTagged21 B6 tags6_4 + 0 = (0) := by decide +kernel


theorem score6_11 : taggedBlock11 B6 tags6_6 = (-86535909196968591360000000000000) := by decide +kernel


theorem score6_12 : taggedBlock12 B6 tags6_6 = (0) := by decide +kernel


theorem score6_13 : fastTagged29 B6 tags6_3 + 0 = (0) := by decide +kernel


theorem score6_14 : fastTagged30 B6 tags6_4 + 0 = (700903869327454379256765849600) := by decide +kernel


theorem score6_15 : fastTagged31 B6 tags6_4 + 0 = (19505948375772047263119183452160) := by decide +kernel


theorem score6_16 : taggedBlock16 B6 tags6_6 = (44702763090979434381981976320000) := by decide +kernel


theorem score6_17 : fastTagged37 B6 tags6_3 + 0 = (-9410222705475920876349371539200) := by decide +kernel


theorem score6_18 : taggedBlock18 B6 tags6_6 = (0) := by decide +kernel


theorem score6_19 : fastTagged43 B6 tags6_4 + 0 = (-31522600081410697900181276144640) := by decide +kernel


theorem score6_20 : taggedBlock20 B6 tags6_6 = (0) := by decide +kernel


theorem score6_21 : fastTagged48 B6 tags6_3 + 0 = (-6609588321220886129335409664000) := by decide +kernel


theorem score6_22 : fastTagged49 B6 tags6_2 + 0 = (-8990743866553329121438686720000) := by decide +kernel


theorem score6_23 : taggedBlock23 B6 tags6_6 = (0) := by decide +kernel


theorem score6_24 : fastTagged51 B6 tags6_2 + 0 = (2502419217449625313027133299200) := by decide +kernel


theorem score6_25 : Erdos23Certificate89H8.block25 B6 = (-43386896395017939456000000000000) := by decide +kernel


theorem score6_26 : taggedBlock26 B6 tags6_6 = (0) := by decide +kernel


theorem score6_27 : Erdos23Certificate89H8.compressedBlock27 B6 = (23761906926660080640000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked6 : score (Erdos23Enumeration.matrix 8 0x20c021) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B6 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B6 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B6 x y = Erdos23Certificate89H8Core.B6 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B6 symmetric Erdos23Certificate89H8Core.tags6_2  Erdos23Certificate89H8Core.tags6_3  Erdos23Certificate89H8Core.tags6_4  Erdos23Certificate89H8Core.tags6_6
    Erdos23Certificate89H8Core.tagsOK6_2 Erdos23Certificate89H8Core.labelsOK6_2 Erdos23Certificate89H8Core.tagsOK6_3 Erdos23Certificate89H8Core.labelsOK6_3 Erdos23Certificate89H8Core.tagsOK6_4 Erdos23Certificate89H8Core.labelsOK6_4 Erdos23Certificate89H8Core.tagsOK6_6 Erdos23Certificate89H8Core.labelsOK6_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score6_0, Erdos23Certificate89H8Core.score6_1, Erdos23Certificate89H8Core.score6_2, Erdos23Certificate89H8Core.score6_3, Erdos23Certificate89H8Core.score6_4, Erdos23Certificate89H8Core.score6_5, Erdos23Certificate89H8Core.score6_6, Erdos23Certificate89H8Core.score6_7, Erdos23Certificate89H8Core.score6_8, Erdos23Certificate89H8Core.score6_9, Erdos23Certificate89H8Core.score6_10, Erdos23Certificate89H8Core.score6_11, Erdos23Certificate89H8Core.score6_12, Erdos23Certificate89H8Core.score6_13, Erdos23Certificate89H8Core.score6_14, Erdos23Certificate89H8Core.score6_15, Erdos23Certificate89H8Core.score6_16, Erdos23Certificate89H8Core.score6_17, Erdos23Certificate89H8Core.score6_18, Erdos23Certificate89H8Core.score6_19, Erdos23Certificate89H8Core.score6_20, Erdos23Certificate89H8Core.score6_21, Erdos23Certificate89H8Core.score6_22, Erdos23Certificate89H8Core.score6_23, Erdos23Certificate89H8Core.score6_24, Erdos23Certificate89H8Core.score6_25, Erdos23Certificate89H8Core.score6_26, Erdos23Certificate89H8Core.score6_27]
  decide +kernel

end Erdos23Certificate89H8
