import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags176_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (13, [0, 7, 4, 1]),
  (13, [0, 1, 5, 6]),
  (13, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (30, [0, 4, 2, 7]),
  (13, [0, 2, 5, 6]),
  (13, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (13, [4, 7, 0, 3]),
  (3, [6, 0, 3, 5]),
  (1, [0, 7, 3, 5]),
  (13, [0, 6, 3, 7]),
  (1, [0, 6, 4, 5]),
  (3, [7, 0, 4, 5]),
  (13, [0, 7, 4, 6]),
  (3, [0, 6, 7, 5]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (3, [4, 2, 7, 1]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (13, [3, 4, 7, 1]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (12, [1, 4, 7, 5]),
  (1, [4, 7, 1, 6]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (11, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (1, [2, 5, 3, 7]),
  (1, [3, 6, 2, 7]),
  (3, [2, 4, 5, 6]),
  (13, [2, 4, 7, 5]),
  (3, [4, 2, 7, 6]),
  (1, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (3, [4, 3, 7, 5]),
  (13, [3, 4, 7, 6]),
  (1, [3, 6, 5, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK176_4 : checkFootprintTags host176 4 tags176_4 = true := by decide +kernel
theorem tagLabelsOK176_4 : checkTagLabels models4 tags176_4 = true := by decide +kernel

def tags176_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (94, [0, 4, 2, 7, 1]),
  (94, [0, 5, 1, 2, 6]),
  (94, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (236, [0, 3, 4, 7, 1]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 0, 7, 3, 5]),
  (94, [0, 3, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (86, [1, 7, 0, 4, 5]),
  (77, [0, 7, 4, 1, 6]),
  (77, [0, 1, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (94, [4, 0, 2, 7, 3]),
  (86, [2, 6, 0, 3, 5]),
  (13, [0, 2, 5, 7, 3]),
  (77, [0, 6, 3, 2, 7]),
  (77, [2, 0, 6, 4, 5]),
  (94, [2, 7, 0, 4, 5]),
  (94, [0, 4, 2, 7, 6]),
  (77, [0, 2, 5, 6, 7]),
  (13, [3, 6, 0, 4, 5]),
  (13, [4, 7, 0, 3, 5]),
  (236, [0, 3, 4, 7, 6]),
  (13, [0, 6, 3, 7, 5]),
  (13, [0, 7, 4, 6, 5]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (77, [4, 3, 1, 2, 7]),
  (86, [3, 5, 1, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (3, [3, 1, 6, 2, 7]),
  (13, [2, 5, 1, 4, 6]),
  (86, [4, 5, 2, 1, 7]),
  (3, [4, 2, 7, 1, 6]),
  (3, [5, 1, 2, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (86, [1, 4, 3, 7, 5]),
  (77, [3, 4, 7, 1, 6]),
  (13, [1, 3, 6, 5, 7]),
  (12, [1, 4, 7, 5, 6]),
  (86, [2, 3, 4, 6, 5]),
  (77, [4, 2, 5, 3, 7]),
  (77, [4, 3, 6, 2, 7]),
  (12, [2, 3, 6, 5, 7]),
  (13, [2, 4, 7, 5, 6]),
  (13, [3, 4, 7, 6, 5])
]
theorem tagsOK176_5 : checkFootprintTags host176 5 tags176_5 = true := by decide +kernel
theorem tagLabelsOK176_5 : checkTagLabels models5 tags176_5 = true := by decide +kernel

def tags176_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (3308, [0, 4, 3, 1, 2, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (1197, [0, 1, 5, 2, 3, 7]),
  (1118, [0, 3, 1, 6, 2, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (3448, [0, 4, 5, 2, 1, 7]),
  (1118, [0, 4, 2, 7, 1, 6]),
  (1118, [0, 5, 1, 2, 6, 7]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (1260, [1, 4, 7, 0, 3, 5]),
  (3308, [0, 3, 4, 7, 1, 6]),
  (1197, [0, 1, 3, 6, 5, 7]),
  (1187, [0, 1, 7, 4, 5, 6]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1197, [2, 4, 7, 0, 3, 5]),
  (3308, [0, 4, 3, 6, 2, 7]),
  (1187, [0, 2, 6, 3, 5, 7]),
  (1197, [0, 2, 4, 7, 5, 6]),
  (236, [0, 3, 4, 7, 6, 5]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (1260, [4, 1, 5, 2, 3, 7]),
  (1109, [3, 4, 2, 7, 1, 6]),
  (86, [3, 5, 1, 2, 6, 7]),
  (86, [4, 5, 2, 1, 7, 6]),
  (1187, [3, 1, 4, 7, 5, 6]),
  (1187, [4, 2, 3, 6, 5, 7])
]
theorem tagsOK176_6 : checkFootprintTags host176 6 tags176_6 = true := by decide +kernel
theorem tagLabelsOK176_6 : checkTagLabels models6 tags176_6 = true := by decide +kernel

theorem valueTagged176_0 : bTagged0 host176 tags176_4 tags176_5 tags176_6 = 1221200060083200000000000 := by decide +kernel
theorem valueTagged176_1 : bTagged1 host176 tags176_4 tags176_5 tags176_6 = 0 := by decide +kernel
theorem valueTagged176_2 : bTagged2 host176 tags176_4 tags176_5 tags176_6 = 31954044960000000000000 := by decide +kernel
theorem valueTagged176_3 : bTagged3 host176 tags176_4 tags176_5 tags176_6 = 0 := by decide +kernel
theorem valueTagged176_4 : bTagged4 host176 tags176_4 tags176_5 tags176_6 = 0 := by decide +kernel
theorem valueTagged176_5 : bTagged5 host176 tags176_4 tags176_5 tags176_6 = 0 := by decide +kernel
theorem valueTagged176_6 : bTagged6 host176 tags176_4 tags176_5 tags176_6 = 0 := by decide +kernel
theorem valueTagged176_7 : bTagged7 host176 tags176_4 tags176_5 tags176_6 = -1845188900693719015507200 := by decide +kernel
theorem valueTagged176_8 : bTagged8 host176 tags176_4 tags176_5 tags176_6 = -3280953142645068664152000 := by decide +kernel
theorem valueTagged176_9 : bTagged9 host176 tags176_4 tags176_5 tags176_6 = -1065155411851852937760000 := by decide +kernel
theorem valueTagged176_10 : bTagged10 host176 tags176_4 tags176_5 tags176_6 = 0 := by decide +kernel
theorem valueTagged176_11 : bTagged11 host176 tags176_4 tags176_5 tags176_6 = -11521841857758451649986560 := by decide +kernel
theorem valueTagged176_12 : bTagged12 host176 tags176_4 tags176_5 tags176_6 = 0 := by decide +kernel
theorem valueTagged176_13 : bTagged13 host176 tags176_4 tags176_5 tags176_6 = 11493331571499441411340800 := by decide +kernel
theorem valueTagged176_14 : bTagged14 host176 tags176_4 tags176_5 tags176_6 = 3705420986044541700537600 := by decide +kernel
theorem valueTagged176_15 : bTagged15 host176 tags176_4 tags176_5 tags176_6 = 0 := by decide +kernel
theorem valueTagged176_16 : bTagged16 host176 tags176_4 tags176_5 tags176_6 = 0 := by decide +kernel
theorem valueTagged176_17 : bTagged17 host176 tags176_4 tags176_5 tags176_6 = -750728344061417640040320 := by decide +kernel
theorem valueTagged176_18 : bTagged18 host176 tags176_4 tags176_5 tags176_6 = -229493724831797324132160 := by decide +kernel
theorem valueTagged176_19 : bTagged19 host176 tags176_4 tags176_5 tags176_6 = 2183259329539635904191360 := by decide +kernel
end Erdos23Certificate103R1H8Core
