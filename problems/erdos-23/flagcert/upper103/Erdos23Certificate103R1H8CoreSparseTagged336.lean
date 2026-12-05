import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags336_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [2, 0, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (30, [1, 2, 3, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (30, [1, 2, 4, 6]),
  (3, [4, 1, 2, 7]),
  (30, [1, 2, 5, 6]),
  (3, [5, 1, 2, 7]),
  (3, [6, 1, 2, 7]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (3, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (11, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (11, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK336_4 : checkFootprintTags host336 4 tags336_4 = true := by decide +kernel
theorem tagLabelsOK336_4 : checkTagLabels models4 tags336_4 = true := by decide +kernel

def tags336_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (222, [1, 2, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (222, [1, 2, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (30, [0, 6, 1, 2, 7]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (75, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (11, [1, 0, 4, 6, 7]),
  (11, [1, 0, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (75, [2, 0, 3, 5, 6]),
  (11, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (75, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 6, 7]),
  (11, [2, 0, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (222, [1, 2, 3, 4, 5]),
  (222, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (222, [1, 2, 3, 5, 6]),
  (30, [1, 2, 3, 5, 7]),
  (30, [1, 2, 3, 6, 7]),
  (222, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (30, [1, 2, 4, 6, 7]),
  (30, [1, 2, 5, 6, 7]),
  (75, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (11, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (11, [1, 4, 5, 6, 7]),
  (75, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (11, [2, 3, 4, 6, 7]),
  (11, [2, 3, 5, 6, 7]),
  (11, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK336_5 : checkFootprintTags host336 5 tags336_5 = true := by decide +kernel
theorem tagLabelsOK336_5 : checkTagLabels models5 tags336_5 = true := by decide +kernel

def tags336_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3294, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3294, [1, 2, 0, 3, 5, 6]),
  (222, [1, 2, 0, 3, 5, 7]),
  (222, [1, 2, 0, 3, 6, 7]),
  (3294, [1, 2, 0, 4, 5, 6]),
  (222, [1, 2, 0, 4, 5, 7]),
  (222, [1, 2, 0, 4, 6, 7]),
  (222, [1, 2, 0, 5, 6, 7]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (75, [1, 0, 3, 4, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (75, [1, 0, 4, 5, 6, 7]),
  (1099, [2, 0, 3, 4, 5, 6]),
  (75, [2, 0, 3, 4, 5, 7]),
  (75, [2, 0, 3, 4, 6, 7]),
  (75, [2, 0, 3, 5, 6, 7]),
  (75, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (3294, [1, 2, 3, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5, 7]),
  (222, [1, 2, 3, 4, 6, 7]),
  (222, [1, 2, 3, 5, 6, 7]),
  (222, [1, 2, 4, 5, 6, 7]),
  (75, [1, 3, 4, 5, 6, 7]),
  (75, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK336_6 : checkFootprintTags host336 6 tags336_6 = true := by decide +kernel
theorem tagLabelsOK336_6 : checkTagLabels models6 tags336_6 = true := by decide +kernel

theorem valueTagged336_0 : bTagged0 host336 tags336_4 tags336_5 tags336_6 = 1475370796032000000000000 := by decide +kernel
theorem valueTagged336_2 : bTagged2 host336 tags336_4 tags336_5 tags336_6 = 207830992320000000000000 := by decide +kernel
theorem valueTagged336_3 : bTagged3 host336 tags336_4 tags336_5 tags336_6 = 14054167728112639354348800 := by decide +kernel
theorem valueTagged336_5 : bTagged5 host336 tags336_4 tags336_5 tags336_6 = -3990718999274108381568000 := by decide +kernel
theorem valueTagged336_6 : bTagged6 host336 tags336_4 tags336_5 tags336_6 = 0 := by decide +kernel
theorem valueTagged336_7 : bTagged7 host336 tags336_4 tags336_5 tags336_6 = 0 := by decide +kernel
theorem valueTagged336_8 : bTagged8 host336 tags336_4 tags336_5 tags336_6 = 0 := by decide +kernel
theorem valueTagged336_9 : bTagged9 host336 tags336_4 tags336_5 tags336_6 = 0 := by decide +kernel
theorem valueTagged336_10 : bTagged10 host336 tags336_4 tags336_5 tags336_6 = -4155086238688173560832000 := by decide +kernel
theorem valueTagged336_11 : bTagged11 host336 tags336_4 tags336_5 tags336_6 = 0 := by decide +kernel
theorem valueTagged336_12 : bTagged12 host336 tags336_4 tags336_5 tags336_6 = 0 := by decide +kernel
theorem valueTagged336_13 : bTagged13 host336 tags336_4 tags336_5 tags336_6 = -4182536989440000000000000 := by decide +kernel
theorem valueTagged336_14 : bTagged14 host336 tags336_4 tags336_5 tags336_6 = 0 := by decide +kernel
theorem valueTagged336_15 : bTagged15 host336 tags336_4 tags336_5 tags336_6 = 0 := by decide +kernel
theorem valueTagged336_16 : bTagged16 host336 tags336_4 tags336_5 tags336_6 = -1813485752640000000000000 := by decide +kernel
theorem valueTagged336_17 : bTagged17 host336 tags336_4 tags336_5 tags336_6 = 0 := by decide +kernel
theorem valueTagged336_18 : bTagged18 host336 tags336_4 tags336_5 tags336_6 = 234357875908098658560000 := by decide +kernel
theorem valueTagged336_19 : bTagged19 host336 tags336_4 tags336_5 tags336_6 = 1853073150649316194713600 := by decide +kernel
end Erdos23Certificate103R1H8Core
