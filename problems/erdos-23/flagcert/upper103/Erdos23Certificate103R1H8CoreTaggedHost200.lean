import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags200_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (12, [0, 4, 5, 1]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (12, [0, 6, 7, 1]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (12, [0, 4, 5, 2]),
  (1, [0, 2, 4, 6]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (1, [4, 5, 0, 3]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (1, [6, 7, 0, 3]),
  (1, [4, 5, 0, 6]),
  (1, [4, 5, 0, 7]),
  (1, [6, 7, 0, 4]),
  (1, [6, 7, 0, 5]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (1, [6, 7, 1, 2]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (1, [4, 5, 1, 6]),
  (1, [4, 5, 1, 7]),
  (1, [6, 7, 1, 4]),
  (1, [6, 7, 1, 5]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (1, [6, 7, 2, 4]),
  (1, [6, 7, 2, 5]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (12, [4, 6, 7, 5])
]
theorem tagsOK200_4 : checkFootprintTags host200 4 tags200_4 = true := by decide +kernel
theorem tagLabelsOK200_4 : checkTagLabels models4 tags200_4 = true := by decide +kernel

def tags200_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (3, [0, 1, 2, 4, 6]),
  (3, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (76, [0, 6, 7, 1, 2]),
  (76, [1, 4, 5, 0, 3]),
  (3, [1, 0, 3, 4, 6]),
  (3, [1, 0, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (12, [0, 4, 5, 1, 6]),
  (12, [0, 4, 5, 1, 7]),
  (12, [0, 6, 7, 1, 4]),
  (12, [0, 6, 7, 1, 5]),
  (76, [2, 4, 5, 0, 3]),
  (3, [2, 0, 3, 4, 6]),
  (3, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (12, [0, 4, 5, 2, 6]),
  (12, [0, 4, 5, 2, 7]),
  (12, [0, 6, 7, 2, 4]),
  (12, [0, 6, 7, 2, 5]),
  (1, [4, 5, 0, 3, 6]),
  (1, [4, 5, 0, 3, 7]),
  (1, [6, 7, 0, 3, 4]),
  (1, [6, 7, 0, 3, 5]),
  (12, [4, 6, 7, 5, 0]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (1, [4, 5, 1, 2, 6]),
  (1, [4, 5, 1, 2, 7]),
  (1, [6, 7, 1, 2, 4]),
  (1, [6, 7, 1, 2, 5]),
  (12, [1, 4, 5, 3, 6]),
  (12, [1, 4, 5, 3, 7]),
  (12, [1, 6, 7, 3, 4]),
  (12, [1, 6, 7, 3, 5]),
  (12, [4, 6, 7, 5, 1]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (12, [2, 6, 7, 3, 4]),
  (12, [2, 6, 7, 3, 5]),
  (12, [4, 6, 7, 5, 2]),
  (12, [4, 6, 7, 5, 3])
]
theorem tagsOK200_5 : checkFootprintTags host200 5 tags200_5 = true := by decide +kernel
theorem tagLabelsOK200_5 : checkTagLabels models5 tags200_5 = true := by decide +kernel

def tags200_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (30, [0, 3, 1, 2, 4, 6]),
  (30, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (76, [0, 4, 5, 1, 2, 6]),
  (76, [0, 4, 5, 1, 2, 7]),
  (76, [0, 6, 7, 1, 2, 4]),
  (76, [0, 6, 7, 1, 2, 5]),
  (76, [1, 4, 5, 0, 3, 6]),
  (76, [1, 4, 5, 0, 3, 7]),
  (76, [1, 6, 7, 0, 3, 4]),
  (76, [1, 6, 7, 0, 3, 5]),
  (1184, [0, 4, 6, 7, 5, 1]),
  (76, [2, 4, 5, 0, 3, 6]),
  (76, [2, 4, 5, 0, 3, 7]),
  (76, [2, 6, 7, 0, 3, 4]),
  (76, [2, 6, 7, 0, 3, 5]),
  (1184, [0, 4, 6, 7, 5, 2]),
  (12, [4, 6, 7, 5, 0, 3]),
  (76, [3, 4, 5, 1, 2, 6]),
  (76, [3, 4, 5, 1, 2, 7]),
  (76, [3, 6, 7, 1, 2, 4]),
  (76, [3, 6, 7, 1, 2, 5]),
  (12, [4, 6, 7, 5, 1, 2]),
  (1184, [1, 4, 6, 7, 5, 3]),
  (1184, [2, 4, 6, 7, 5, 3])
]
theorem tagsOK200_6 : checkFootprintTags host200 6 tags200_6 = true := by decide +kernel
theorem tagLabelsOK200_6 : checkTagLabels models6 tags200_6 = true := by decide +kernel

theorem valueTagged200_0 : bTagged0 host200 tags200_4 tags200_5 tags200_6 = -22607899156684800000000000 := by decide +kernel
theorem valueTagged200_1 : bTagged1 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_2 : bTagged2 host200 tags200_4 tags200_5 tags200_6 = 624318829440000000000000 := by decide +kernel
theorem valueTagged200_3 : bTagged3 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_4 : bTagged4 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_5 : bTagged5 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_6 : bTagged6 host200 tags200_4 tags200_5 tags200_6 = -132130239183016308737740800 := by decide +kernel
theorem valueTagged200_7 : bTagged7 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_8 : bTagged8 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_9 : bTagged9 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_10 : bTagged10 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_11 : bTagged11 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_12 : bTagged12 host200 tags200_4 tags200_5 tags200_6 = 89038915007154620767488000 := by decide +kernel
theorem valueTagged200_13 : bTagged13 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_14 : bTagged14 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_15 : bTagged15 host200 tags200_4 tags200_5 tags200_6 = -9842811013106864963020800 := by decide +kernel
theorem valueTagged200_16 : bTagged16 host200 tags200_4 tags200_5 tags200_6 = 67478220113733744926054400 := by decide +kernel
theorem valueTagged200_17 : bTagged17 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
theorem valueTagged200_18 : bTagged18 host200 tags200_4 tags200_5 tags200_6 = 7381226870239359268454400 := by decide +kernel
theorem valueTagged200_19 : bTagged19 host200 tags200_4 tags200_5 tags200_6 = 0 := by decide +kernel
end Erdos23Certificate103R1H8Core
