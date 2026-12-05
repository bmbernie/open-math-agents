import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags285_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (11, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (11, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (30, [0, 5, 1, 7]),
  (13, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [0, 2, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (11, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (13, [0, 7, 5, 2]),
  (13, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (3, [0, 4, 7, 3]),
  (0, [0, 3, 5, 6]),
  (3, [7, 0, 5, 3]),
  (1, [0, 7, 3, 6]),
  (3, [4, 0, 5, 6]),
  (30, [0, 5, 4, 7]),
  (3, [0, 4, 7, 6]),
  (3, [7, 0, 5, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (0, [1, 2, 4, 7]),
  (13, [1, 6, 2, 5]),
  (3, [5, 1, 7, 2]),
  (3, [6, 1, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (1, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (3, [1, 3, 6, 7]),
  (13, [1, 5, 4, 6]),
  (11, [5, 1, 4, 7]),
  (1, [1, 6, 4, 7]),
  (13, [1, 5, 7, 6]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (12, [2, 5, 7, 3]),
  (3, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (3, [5, 4, 7, 2]),
  (1, [2, 6, 4, 7]),
  (12, [2, 5, 7, 6]),
  (1, [4, 5, 3, 6]),
  (3, [5, 4, 7, 3]),
  (0, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (3, [5, 4, 7, 6])
]
theorem tagsOK285_4 : checkFootprintTags host285 4 tags285_4 = true := by decide +kernel
theorem tagLabelsOK285_4 : checkTagLabels models4 tags285_4 = true := by decide +kernel

def tags285_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (75, [0, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5]),
  (94, [0, 5, 1, 7, 2]),
  (94, [0, 6, 1, 2, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (77, [0, 1, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (94, [1, 7, 0, 5, 3]),
  (77, [1, 0, 7, 3, 6]),
  (94, [1, 4, 0, 5, 6]),
  (222, [0, 5, 1, 4, 7]),
  (77, [0, 1, 6, 4, 7]),
  (94, [1, 7, 0, 5, 6]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (77, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (86, [2, 7, 0, 5, 3]),
  (77, [2, 0, 7, 3, 6]),
  (86, [2, 4, 0, 5, 6]),
  (94, [0, 5, 4, 7, 2]),
  (77, [0, 2, 6, 4, 7]),
  (86, [2, 7, 0, 5, 6]),
  (3, [4, 0, 5, 3, 6]),
  (30, [0, 5, 4, 7, 3]),
  (3, [0, 4, 7, 3, 6]),
  (3, [7, 0, 5, 3, 6]),
  (30, [0, 5, 4, 7, 6]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (94, [1, 2, 3, 6, 5]),
  (86, [3, 5, 1, 7, 2]),
  (30, [1, 2, 3, 6, 7]),
  (86, [5, 6, 1, 2, 4]),
  (11, [5, 1, 4, 7, 2]),
  (3, [6, 1, 2, 4, 7]),
  (86, [5, 6, 1, 2, 7]),
  (77, [1, 5, 4, 3, 6]),
  (77, [5, 1, 3, 4, 7]),
  (3, [1, 3, 6, 4, 7]),
  (77, [1, 5, 7, 3, 6]),
  (77, [5, 1, 6, 4, 7]),
  (76, [2, 4, 5, 3, 6]),
  (76, [5, 2, 3, 4, 7]),
  (3, [2, 3, 6, 4, 7]),
  (76, [2, 5, 7, 3, 6]),
  (76, [5, 2, 6, 4, 7]),
  (3, [5, 4, 7, 3, 6])
]
theorem tagsOK285_5 : checkFootprintTags host285 5 tags285_5 = true := by decide +kernel
theorem tagLabelsOK285_5 : checkTagLabels models5 tags285_5 = true := by decide +kernel

def tags285_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (1118, [0, 3, 1, 2, 4, 7]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (3448, [0, 3, 5, 1, 7, 2]),
  (3302, [1, 2, 0, 7, 3, 6]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (1246, [0, 5, 1, 4, 7, 2]),
  (1118, [0, 6, 1, 2, 4, 7]),
  (3448, [0, 5, 6, 1, 2, 7]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (3302, [0, 5, 1, 3, 4, 7]),
  (1109, [0, 1, 3, 6, 4, 7]),
  (1118, [1, 7, 0, 5, 3, 6]),
  (3302, [0, 5, 1, 6, 4, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (3298, [0, 5, 2, 3, 4, 7]),
  (1109, [0, 2, 3, 6, 4, 7]),
  (1110, [2, 7, 0, 5, 3, 6]),
  (3298, [0, 5, 2, 6, 4, 7]),
  (30, [0, 5, 4, 7, 3, 6]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (1110, [5, 3, 1, 2, 4, 7]),
  (30, [1, 2, 3, 6, 4, 7]),
  (3298, [1, 2, 5, 7, 3, 6]),
  (1110, [5, 6, 1, 2, 4, 7]),
  (1109, [1, 5, 4, 7, 3, 6]),
  (1108, [2, 5, 4, 7, 3, 6])
]
theorem tagsOK285_6 : checkFootprintTags host285 6 tags285_6 = true := by decide +kernel
theorem tagLabelsOK285_6 : checkTagLabels models6 tags285_6 = true := by decide +kernel

theorem valueTagged285_0 : bTagged0 host285 tags285_4 tags285_5 tags285_6 = 4676658466867200000000000 := by decide +kernel
theorem valueTagged285_1 : bTagged1 host285 tags285_4 tags285_5 tags285_6 = 0 := by decide +kernel
theorem valueTagged285_2 : bTagged2 host285 tags285_4 tags285_5 tags285_6 = -367052300736000000000000 := by decide +kernel
theorem valueTagged285_3 : bTagged3 host285 tags285_4 tags285_5 tags285_6 = -1954548517593079960818240 := by decide +kernel
theorem valueTagged285_4 : bTagged4 host285 tags285_4 tags285_5 tags285_6 = 0 := by decide +kernel
theorem valueTagged285_5 : bTagged5 host285 tags285_4 tags285_5 tags285_6 = 0 := by decide +kernel
theorem valueTagged285_6 : bTagged6 host285 tags285_4 tags285_5 tags285_6 = 0 := by decide +kernel
theorem valueTagged285_7 : bTagged7 host285 tags285_4 tags285_5 tags285_6 = 0 := by decide +kernel
theorem valueTagged285_8 : bTagged8 host285 tags285_4 tags285_5 tags285_6 = 15774964671490274583878400 := by decide +kernel
theorem valueTagged285_9 : bTagged9 host285 tags285_4 tags285_5 tags285_6 = 0 := by decide +kernel
theorem valueTagged285_10 : bTagged10 host285 tags285_4 tags285_5 tags285_6 = 2225905807104000000000000 := by decide +kernel
theorem valueTagged285_11 : bTagged11 host285 tags285_4 tags285_5 tags285_6 = 0 := by decide +kernel
theorem valueTagged285_12 : bTagged12 host285 tags285_4 tags285_5 tags285_6 = -12135044088750806729740800 := by decide +kernel
theorem valueTagged285_13 : bTagged13 host285 tags285_4 tags285_5 tags285_6 = 0 := by decide +kernel
theorem valueTagged285_14 : bTagged14 host285 tags285_4 tags285_5 tags285_6 = -3860008196904537961881600 := by decide +kernel
theorem valueTagged285_15 : bTagged15 host285 tags285_4 tags285_5 tags285_6 = 2946734328588131929190400 := by decide +kernel
theorem valueTagged285_16 : bTagged16 host285 tags285_4 tags285_5 tags285_6 = -4270605342486853004006400 := by decide +kernel
theorem valueTagged285_17 : bTagged17 host285 tags285_4 tags285_5 tags285_6 = 323297316803818489386240 := by decide +kernel
theorem valueTagged285_18 : bTagged18 host285 tags285_4 tags285_5 tags285_6 = -2400889119288719031934080 := by decide +kernel
theorem valueTagged285_19 : bTagged19 host285 tags285_4 tags285_5 tags285_6 = -1017697529204075138674560 := by decide +kernel
end Erdos23Certificate103R1H8Core
