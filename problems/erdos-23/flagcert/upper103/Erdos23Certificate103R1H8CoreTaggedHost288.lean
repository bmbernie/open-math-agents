import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags288_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (30, [0, 6, 2, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (11, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (3, [4, 0, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 2, 4, 1]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (13, [4, 5, 1, 6]),
  (3, [5, 1, 4, 7]),
  (1, [4, 6, 1, 7]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (13, [2, 6, 4, 3]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (13, [4, 6, 2, 5]),
  (1, [4, 5, 2, 7]),
  (3, [6, 2, 4, 7]),
  (1, [2, 6, 5, 7]),
  (3, [4, 5, 6, 3]),
  (1, [4, 5, 3, 7]),
  (1, [4, 6, 3, 7]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 6, 7])
]
theorem tagsOK288_4 : checkFootprintTags host288 4 tags288_4 = true := by decide +kernel
theorem tagLabelsOK288_4 : checkTagLabels models4 tags288_4 = true := by decide +kernel

def tags288_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 2, 4, 1]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (94, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (94, [4, 1, 0, 5, 6]),
  (30, [0, 5, 1, 4, 7]),
  (13, [0, 4, 6, 1, 7]),
  (3, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (94, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (94, [4, 2, 0, 6, 5]),
  (13, [0, 4, 5, 2, 7]),
  (30, [0, 6, 2, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (11, [4, 0, 5, 6, 3]),
  (3, [4, 0, 5, 3, 7]),
  (3, [4, 0, 6, 3, 7]),
  (0, [0, 3, 5, 6, 7]),
  (11, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (86, [3, 6, 2, 4, 1]),
  (3, [3, 1, 2, 4, 7]),
  (86, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (13, [2, 3, 1, 6, 7]),
  (86, [5, 6, 4, 2, 1]),
  (3, [5, 1, 4, 2, 7]),
  (3, [6, 2, 4, 1, 7]),
  (12, [1, 2, 6, 5, 7]),
  (86, [1, 4, 5, 6, 3]),
  (13, [1, 5, 4, 3, 7]),
  (12, [1, 4, 6, 3, 7]),
  (3, [1, 3, 5, 6, 7]),
  (13, [4, 5, 1, 6, 7]),
  (86, [2, 4, 6, 5, 3]),
  (12, [2, 4, 5, 3, 7]),
  (13, [2, 6, 4, 3, 7]),
  (3, [2, 3, 6, 5, 7]),
  (13, [4, 6, 2, 5, 7]),
  (3, [4, 5, 6, 3, 7])
]
theorem tagsOK288_5 : checkFootprintTags host288 5 tags288_5 = true := by decide +kernel
theorem tagLabelsOK288_5 : checkTagLabels models5 tags288_5 = true := by decide +kernel

def tags288_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3448, [0, 3, 6, 2, 4, 1]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (94, [1, 2, 0, 3, 5, 7]),
  (94, [2, 1, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 4, 2, 1]),
  (94, [0, 5, 1, 4, 2, 7]),
  (94, [0, 6, 2, 4, 1, 7]),
  (86, [1, 2, 0, 6, 5, 7]),
  (1182, [1, 4, 0, 5, 6, 3]),
  (94, [1, 4, 0, 5, 3, 7]),
  (86, [1, 4, 0, 6, 3, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (94, [4, 1, 0, 5, 6, 7]),
  (1182, [2, 4, 0, 6, 5, 3]),
  (86, [2, 4, 0, 5, 3, 7]),
  (94, [2, 4, 0, 6, 3, 7]),
  (11, [2, 0, 3, 6, 5, 7]),
  (94, [4, 2, 0, 6, 5, 7]),
  (11, [4, 0, 5, 6, 3, 7]),
  (3440, [1, 2, 4, 6, 5, 3]),
  (86, [3, 5, 1, 4, 2, 7]),
  (86, [3, 6, 2, 4, 1, 7]),
  (86, [1, 2, 3, 6, 5, 7]),
  (86, [5, 6, 4, 2, 1, 7]),
  (86, [1, 4, 5, 6, 3, 7]),
  (86, [2, 4, 6, 5, 3, 7])
]
theorem tagsOK288_6 : checkFootprintTags host288 6 tags288_6 = true := by decide +kernel
theorem tagLabelsOK288_6 : checkTagLabels models6 tags288_6 = true := by decide +kernel

theorem valueTagged288_0 : bTagged0 host288 tags288_4 tags288_5 tags288_6 = 3334833485568000000000000 := by decide +kernel
theorem valueTagged288_1 : bTagged1 host288 tags288_4 tags288_5 tags288_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged288_2 : bTagged2 host288 tags288_4 tags288_5 tags288_6 = 15761444832000000000000 := by decide +kernel
theorem valueTagged288_3 : bTagged3 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_4 : bTagged4 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_5 : bTagged5 host288 tags288_4 tags288_5 tags288_6 = 236473337408198261875200 := by decide +kernel
theorem valueTagged288_6 : bTagged6 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_7 : bTagged7 host288 tags288_4 tags288_5 tags288_6 = 1394000441804817782265600 := by decide +kernel
theorem valueTagged288_8 : bTagged8 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_9 : bTagged9 host288 tags288_4 tags288_5 tags288_6 = 315731363589676341014400 := by decide +kernel
theorem valueTagged288_10 : bTagged10 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_11 : bTagged11 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_12 : bTagged12 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_13 : bTagged13 host288 tags288_4 tags288_5 tags288_6 = 105721259553181210348800 := by decide +kernel
theorem valueTagged288_14 : bTagged14 host288 tags288_4 tags288_5 tags288_6 = -5911026889890056207040000 := by decide +kernel
theorem valueTagged288_15 : bTagged15 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_16 : bTagged16 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_17 : bTagged17 host288 tags288_4 tags288_5 tags288_6 = 0 := by decide +kernel
theorem valueTagged288_18 : bTagged18 host288 tags288_4 tags288_5 tags288_6 = 294618632039061769929600 := by decide +kernel
theorem valueTagged288_19 : bTagged19 host288 tags288_4 tags288_5 tags288_6 = -128304299962480600653120 := by decide +kernel
end Erdos23Certificate103R1H8Core
