import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B368 : Matrix 8 := fromRows 8 #[102, 153, 25, 38, 70, 9, 17, 2]

def tags368_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK368_2 : checkFootprintTags B368 2 tags368_2 = true := by decide +kernel
theorem labelsOK368_2 : checkTagLabels models2 tags368_2 = true := by decide +kernel

def tags368_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (3, [1, 4, 7]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (0, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK368_3 : checkFootprintTags B368 3 tags368_3 = true := by decide +kernel
theorem labelsOK368_3 : checkTagLabels models3 tags368_3 = true := by decide +kernel

def tags368_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (11, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 1, 7, 5]), (13, [0, 1, 7, 6]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (3, [5, 0, 3, 7]), (1, [0, 6, 3, 7]), (13, [0, 6, 4, 5]), (1, [0, 5, 4, 7]), (3, [6, 0, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (1, [1, 7, 2, 6]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (11, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [1, 3, 5, 7]), (3, [1, 3, 7, 6]), (3, [4, 1, 6, 5]), (3, [1, 4, 7, 5]), (13, [1, 4, 6, 7]), (1, [1, 7, 5, 6]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (3, [4, 2, 6, 5]), (1, [2, 4, 5, 7]), (3, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (12, [3, 4, 6, 5]), (1, [3, 5, 4, 7]), (1, [4, 6, 3, 7]), (1, [3, 5, 6, 7]), (1, [4, 6, 5, 7])]
theorem tagsOK368_4 : checkFootprintTags B368 4 tags368_4 = true := by decide +kernel
theorem labelsOK368_4 : checkTagLabels models4 tags368_4 = true := by decide +kernel

def tags368_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (1246, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (3302, [0, 3, 1, 7, 2, 5]), (1197, [0, 1, 3, 2, 7, 6]), (1246, [0, 4, 1, 2, 6, 5]), (1197, [0, 1, 4, 2, 7, 5]), (3302, [0, 4, 1, 7, 2, 6]), (1101, [0, 1, 7, 2, 5, 6]), (3448, [0, 3, 4, 1, 6, 5]), (1118, [1, 5, 0, 3, 4, 7]), (1118, [1, 6, 0, 4, 3, 7]), (1197, [0, 1, 3, 5, 7, 6]), (1197, [0, 1, 4, 6, 7, 5]), (3448, [0, 3, 4, 2, 6, 5]), (94, [2, 5, 0, 3, 4, 7]), (94, [2, 6, 0, 4, 3, 7]), (94, [0, 3, 2, 5, 6, 7]), (94, [0, 4, 2, 6, 5, 7]), (86, [5, 6, 0, 4, 3, 7]), (1182, [3, 4, 1, 2, 6, 5]), (1197, [1, 3, 2, 4, 5, 7]), (1197, [1, 4, 2, 3, 6, 7]), (77, [3, 1, 7, 2, 5, 6]), (77, [4, 1, 7, 2, 6, 5]), (1187, [1, 3, 4, 6, 5, 7]), (86, [3, 4, 2, 6, 5, 7])]
theorem tagsOK368_6 : checkFootprintTags B368 6 tags368_6 = true := by decide +kernel
theorem labelsOK368_6 : checkTagLabels models6 tags368_6 = true := by decide +kernel


theorem score368_0 : Erdos23Certificate89H8.block0 B368 = (-34668739754739256320000000000000) := by decide +kernel


theorem score368_1 : fastTagged1 B368 tags368_4 + 0 = (-1288477377273516373884321279360) := by decide +kernel


theorem score368_2 : Erdos23Certificate89H8.independentPairScore B368 + (tg3 B368 tags368_6 + 0) = (0) := by decide +kernel


theorem score368_3 : fastTagged4 B368 tags368_4 + 0 = (-112442724724552140927941856000) := by decide +kernel


theorem score368_4 : taggedBlock4 B368 tags368_6 = (-23035229841026656882698056064000) := by decide +kernel


theorem score368_5 : Erdos23Certificate89H8.block5 B368 = (-1663330354407025920000000000000) := by decide +kernel


theorem score368_6 : taggedBlock6 B368 tags368_6 = (12070361635619575690883238912000) := by decide +kernel


theorem score368_7 : taggedBlock7 B368 tags368_6 = (0) := by decide +kernel


theorem score368_8 : fastTagged15 B368 tags368_4 + 0 = (-24769177247343932964617359121280) := by decide +kernel


theorem score368_9 : taggedBlock9 B368 tags368_6 = (61909428140978140800000000000000) := by decide +kernel


theorem score368_10 : fastTagged21 B368 tags368_4 + 0 = (-4939359140058914882806038593280) := by decide +kernel


theorem score368_11 : taggedBlock11 B368 tags368_6 = (-1794574855516988160000000000000) := by decide +kernel


theorem score368_12 : taggedBlock12 B368 tags368_6 = (39965946255710576640000000000000) := by decide +kernel


theorem score368_13 : fastTagged29 B368 tags368_3 + 0 = (-1115948434607313196389296227200) := by decide +kernel


theorem score368_14 : fastTagged30 B368 tags368_4 + 0 = (-8948436631227398744090041420800) := by decide +kernel


theorem score368_15 : fastTagged31 B368 tags368_4 + 0 = (-18972919623896281226701546828800) := by decide +kernel


theorem score368_16 : taggedBlock16 B368 tags368_6 = (-194812387828248960000000000000) := by decide +kernel


theorem score368_17 : fastTagged37 B368 tags368_3 + 0 = (-6354495450512346120420583238400) := by decide +kernel


theorem score368_18 : taggedBlock18 B368 tags368_6 = (5603101276255116480000000000000) := by decide +kernel


theorem score368_19 : fastTagged43 B368 tags368_4 + 0 = (4572607100831586205926776870400) := by decide +kernel


theorem score368_20 : taggedBlock20 B368 tags368_6 = (26046633428242479360000000000000) := by decide +kernel


theorem score368_21 : fastTagged48 B368 tags368_3 + 0 = (-1798484178984087211391345894400) := by decide +kernel


theorem score368_22 : fastTagged49 B368 tags368_2 + 0 = (-2804456703525189124571447904000) := by decide +kernel


theorem score368_23 : taggedBlock23 B368 tags368_6 = (-1567362215178587520000000000000) := by decide +kernel


theorem score368_24 : fastTagged51 B368 tags368_2 + 0 = (-1035135180129765578120052364800) := by decide +kernel


theorem score368_25 : Erdos23Certificate89H8.block25 B368 = (-14321670745838125824000000000000) := by decide +kernel


theorem score368_26 : taggedBlock26 B368 tags368_6 = (0) := by decide +kernel


theorem score368_27 : Erdos23Certificate89H8.compressedBlock27 B368 = (-902002681897954560000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked368 : score (Erdos23Enumeration.matrix 8 0x48a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B368 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B368 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B368 x y = Erdos23Certificate89H8Core.B368 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B368 symmetric Erdos23Certificate89H8Core.tags368_2  Erdos23Certificate89H8Core.tags368_3  Erdos23Certificate89H8Core.tags368_4  Erdos23Certificate89H8Core.tags368_6
    Erdos23Certificate89H8Core.tagsOK368_2 Erdos23Certificate89H8Core.labelsOK368_2 Erdos23Certificate89H8Core.tagsOK368_3 Erdos23Certificate89H8Core.labelsOK368_3 Erdos23Certificate89H8Core.tagsOK368_4 Erdos23Certificate89H8Core.labelsOK368_4 Erdos23Certificate89H8Core.tagsOK368_6 Erdos23Certificate89H8Core.labelsOK368_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score368_0, Erdos23Certificate89H8Core.score368_1, Erdos23Certificate89H8Core.score368_2, Erdos23Certificate89H8Core.score368_3, Erdos23Certificate89H8Core.score368_4, Erdos23Certificate89H8Core.score368_5, Erdos23Certificate89H8Core.score368_6, Erdos23Certificate89H8Core.score368_7, Erdos23Certificate89H8Core.score368_8, Erdos23Certificate89H8Core.score368_9, Erdos23Certificate89H8Core.score368_10, Erdos23Certificate89H8Core.score368_11, Erdos23Certificate89H8Core.score368_12, Erdos23Certificate89H8Core.score368_13, Erdos23Certificate89H8Core.score368_14, Erdos23Certificate89H8Core.score368_15, Erdos23Certificate89H8Core.score368_16, Erdos23Certificate89H8Core.score368_17, Erdos23Certificate89H8Core.score368_18, Erdos23Certificate89H8Core.score368_19, Erdos23Certificate89H8Core.score368_20, Erdos23Certificate89H8Core.score368_21, Erdos23Certificate89H8Core.score368_22, Erdos23Certificate89H8Core.score368_23, Erdos23Certificate89H8Core.score368_24, Erdos23Certificate89H8Core.score368_25, Erdos23Certificate89H8Core.score368_26, Erdos23Certificate89H8Core.score368_27]
  decide +kernel

end Erdos23Certificate89H8
