import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags177_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (13, [1, 5, 7, 0]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [2, 5, 7, 0]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (1, [3, 4, 0, 7]),
  (3, [6, 0, 3, 5]),
  (1, [5, 7, 0, 3]),
  (3, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (1, [5, 7, 0, 4]),
  (1, [0, 6, 4, 7]),
  (12, [0, 5, 7, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (13, [1, 5, 7, 3]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (3, [5, 1, 7, 4]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 7, 6]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (3, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (3, [5, 2, 7, 3]),
  (1, [3, 6, 2, 7]),
  (3, [2, 4, 5, 6]),
  (13, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 2, 7, 6]),
  (3, [3, 4, 6, 5]),
  (12, [3, 5, 7, 4]),
  (3, [3, 4, 6, 7]),
  (12, [3, 5, 7, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK177_4 : checkFootprintTags host177 4 tags177_4 = true := by decide +kernel
theorem tagLabelsOK177_4 : checkTagLabels models4 tags177_4 = true := by decide +kernel

def tags177_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [5, 0, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 5, 7, 0, 3]),
  (30, [0, 3, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (13, [1, 5, 7, 0, 4]),
  (3, [0, 1, 6, 4, 7]),
  (86, [0, 5, 1, 7, 6]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (13, [2, 4, 3, 0, 7]),
  (86, [2, 6, 0, 3, 5]),
  (13, [2, 5, 7, 0, 3]),
  (13, [0, 6, 3, 2, 7]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 5, 7, 0, 4]),
  (13, [0, 2, 4, 6, 7]),
  (86, [0, 5, 2, 7, 6]),
  (13, [3, 6, 0, 4, 5]),
  (12, [3, 5, 7, 4, 0]),
  (13, [3, 6, 0, 4, 7]),
  (76, [6, 5, 7, 0, 3]),
  (12, [0, 5, 7, 6, 4]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (77, [5, 1, 3, 2, 7]),
  (3, [3, 1, 6, 2, 7]),
  (13, [2, 5, 1, 4, 6]),
  (77, [5, 2, 4, 1, 7]),
  (1, [2, 4, 1, 6, 7]),
  (11, [5, 1, 2, 7, 6]),
  (77, [3, 1, 5, 4, 6]),
  (86, [3, 5, 1, 7, 4]),
  (11, [3, 1, 4, 6, 7]),
  (86, [3, 5, 1, 7, 6]),
  (3, [5, 1, 7, 4, 6]),
  (86, [2, 3, 4, 6, 5]),
  (86, [4, 5, 2, 7, 3]),
  (13, [3, 4, 2, 6, 7]),
  (76, [5, 3, 6, 2, 7]),
  (13, [2, 5, 7, 4, 6]),
  (76, [3, 5, 7, 4, 6])
]
theorem tagsOK177_5 : checkFootprintTags host177 5 tags177_5 = true := by decide +kernel
theorem tagLabelsOK177_5 : checkTagLabels models5 tags177_5 = true := by decide +kernel

def tags177_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (1197, [1, 5, 2, 0, 7, 3]),
  (94, [0, 3, 1, 6, 2, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1197, [2, 5, 1, 0, 7, 4]),
  (77, [0, 2, 4, 1, 6, 7]),
  (1182, [0, 5, 1, 2, 7, 6]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (1187, [1, 3, 5, 7, 4, 0]),
  (94, [3, 0, 1, 6, 4, 7]),
  (3298, [1, 6, 5, 7, 0, 3]),
  (86, [0, 5, 1, 7, 6, 4]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1187, [2, 4, 5, 7, 3, 0]),
  (236, [0, 3, 4, 2, 6, 7]),
  (1196, [5, 6, 0, 2, 3, 7]),
  (1187, [2, 0, 5, 7, 6, 4]),
  (1185, [3, 6, 5, 7, 0, 4]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (1260, [5, 3, 4, 2, 1, 7]),
  (77, [3, 4, 2, 1, 6, 7]),
  (1110, [5, 3, 1, 6, 2, 7]),
  (77, [5, 2, 4, 1, 7, 6]),
  (1110, [3, 5, 1, 7, 4, 6]),
  (1196, [3, 5, 2, 4, 7, 6])
]
theorem tagsOK177_6 : checkFootprintTags host177 6 tags177_6 = true := by decide +kernel
theorem tagLabelsOK177_6 : checkTagLabels models6 tags177_6 = true := by decide +kernel

theorem valueTagged177_0 : bTagged0 host177 tags177_4 tags177_5 tags177_6 = -749371817088000000000000 := by decide +kernel
theorem valueTagged177_1 : bTagged1 host177 tags177_4 tags177_5 tags177_6 = 0 := by decide +kernel
theorem valueTagged177_2 : bTagged2 host177 tags177_4 tags177_5 tags177_6 = -411893907072000000000000 := by decide +kernel
theorem valueTagged177_3 : bTagged3 host177 tags177_4 tags177_5 tags177_6 = 0 := by decide +kernel
theorem valueTagged177_4 : bTagged4 host177 tags177_4 tags177_5 tags177_6 = 0 := by decide +kernel
theorem valueTagged177_5 : bTagged5 host177 tags177_4 tags177_5 tags177_6 = 0 := by decide +kernel
theorem valueTagged177_6 : bTagged6 host177 tags177_4 tags177_5 tags177_6 = 4333838095816806015360000 := by decide +kernel
theorem valueTagged177_7 : bTagged7 host177 tags177_4 tags177_5 tags177_6 = 2274948816699992306371200 := by decide +kernel
theorem valueTagged177_8 : bTagged8 host177 tags177_4 tags177_5 tags177_6 = 0 := by decide +kernel
theorem valueTagged177_9 : bTagged9 host177 tags177_4 tags177_5 tags177_6 = 3792650057739418745131200 := by decide +kernel
theorem valueTagged177_10 : bTagged10 host177 tags177_4 tags177_5 tags177_6 = -3223458516736159170249600 := by decide +kernel
theorem valueTagged177_11 : bTagged11 host177 tags177_4 tags177_5 tags177_6 = -3168147130607539246936320 := by decide +kernel
theorem valueTagged177_12 : bTagged12 host177 tags177_4 tags177_5 tags177_6 = -190159465720290603264000 := by decide +kernel
theorem valueTagged177_13 : bTagged13 host177 tags177_4 tags177_5 tags177_6 = 1403261123620354617542400 := by decide +kernel
theorem valueTagged177_14 : bTagged14 host177 tags177_4 tags177_5 tags177_6 = -3731575504597856641411200 := by decide +kernel
theorem valueTagged177_15 : bTagged15 host177 tags177_4 tags177_5 tags177_6 = 0 := by decide +kernel
theorem valueTagged177_16 : bTagged16 host177 tags177_4 tags177_5 tags177_6 = 671389754378184647107200 := by decide +kernel
theorem valueTagged177_17 : bTagged17 host177 tags177_4 tags177_5 tags177_6 = -902194769912125223332800 := by decide +kernel
theorem valueTagged177_18 : bTagged18 host177 tags177_4 tags177_5 tags177_6 = -162689699611504430398080 := by decide +kernel
theorem valueTagged177_19 : bTagged19 host177 tags177_4 tags177_5 tags177_6 = 5259326563514269474560 := by decide +kernel
end Erdos23Certificate103R1H8Core
