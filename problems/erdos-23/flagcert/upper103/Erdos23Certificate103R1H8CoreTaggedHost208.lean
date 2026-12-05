import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags208_4 : List (RootTag 8) := [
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
  (12, [0, 4, 6, 1]),
  (12, [0, 4, 7, 1]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (12, [0, 4, 5, 2]),
  (12, [0, 4, 6, 2]),
  (12, [0, 4, 7, 2]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [4, 5, 0, 3]),
  (1, [4, 6, 0, 3]),
  (1, [4, 7, 0, 3]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 5, 6, 0]),
  (3, [4, 5, 7, 0]),
  (3, [4, 6, 7, 0]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (1, [4, 6, 1, 2]),
  (1, [4, 7, 1, 2]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (12, [1, 4, 6, 3]),
  (12, [1, 4, 7, 3]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [4, 5, 6, 1]),
  (3, [4, 5, 7, 1]),
  (3, [4, 6, 7, 1]),
  (0, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (12, [2, 4, 6, 3]),
  (12, [2, 4, 7, 3]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [4, 5, 6, 2]),
  (3, [4, 5, 7, 2]),
  (3, [4, 6, 7, 2]),
  (0, [2, 5, 6, 7]),
  (3, [4, 5, 6, 3]),
  (3, [4, 5, 7, 3]),
  (3, [4, 6, 7, 3]),
  (0, [3, 5, 6, 7]),
  (11, [4, 5, 6, 7])
]
theorem tagsOK208_4 : checkFootprintTags host208 4 tags208_4 = true := by decide +kernel
theorem tagLabelsOK208_4 : checkTagLabels models4 tags208_4 = true := by decide +kernel

def tags208_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (76, [0, 4, 6, 1, 2]),
  (76, [0, 4, 7, 1, 2]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (76, [1, 4, 5, 0, 3]),
  (76, [1, 4, 6, 0, 3]),
  (76, [1, 4, 7, 0, 3]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (76, [4, 0, 1, 5, 6]),
  (76, [4, 0, 1, 5, 7]),
  (76, [4, 0, 1, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (76, [2, 4, 5, 0, 3]),
  (76, [2, 4, 6, 0, 3]),
  (76, [2, 4, 7, 0, 3]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (76, [4, 0, 2, 5, 6]),
  (76, [4, 0, 2, 5, 7]),
  (76, [4, 0, 2, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (3, [4, 5, 6, 0, 3]),
  (3, [4, 5, 7, 0, 3]),
  (3, [4, 6, 7, 0, 3]),
  (0, [0, 3, 5, 6, 7]),
  (11, [4, 5, 6, 7, 0]),
  (76, [3, 4, 5, 1, 2]),
  (76, [3, 4, 6, 1, 2]),
  (76, [3, 4, 7, 1, 2]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 5, 6, 1, 2]),
  (3, [4, 5, 7, 1, 2]),
  (3, [4, 6, 7, 1, 2]),
  (0, [1, 2, 5, 6, 7]),
  (76, [4, 1, 3, 5, 6]),
  (76, [4, 1, 3, 5, 7]),
  (76, [4, 1, 3, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (11, [4, 5, 6, 7, 1]),
  (76, [4, 2, 3, 5, 6]),
  (76, [4, 2, 3, 5, 7]),
  (76, [4, 2, 3, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (11, [4, 5, 6, 7, 2]),
  (11, [4, 5, 6, 7, 3])
]
theorem tagsOK208_5 : checkFootprintTags host208 5 tags208_5 = true := by decide +kernel
theorem tagLabelsOK208_5 : checkTagLabels models5 tags208_5 = true := by decide +kernel

def tags208_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (3296, [0, 3, 4, 6, 1, 2]),
  (3296, [0, 3, 4, 7, 1, 2]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1108, [0, 4, 5, 6, 1, 2]),
  (1108, [0, 4, 5, 7, 1, 2]),
  (1108, [0, 4, 6, 7, 1, 2]),
  (3, [0, 1, 2, 5, 6, 7]),
  (1108, [1, 4, 5, 6, 0, 3]),
  (1108, [1, 4, 5, 7, 0, 3]),
  (1108, [1, 4, 6, 7, 0, 3]),
  (3, [1, 0, 3, 5, 6, 7]),
  (1100, [4, 0, 1, 5, 6, 7]),
  (1108, [2, 4, 5, 6, 0, 3]),
  (1108, [2, 4, 5, 7, 0, 3]),
  (1108, [2, 4, 6, 7, 0, 3]),
  (3, [2, 0, 3, 5, 6, 7]),
  (1100, [4, 0, 2, 5, 6, 7]),
  (11, [4, 5, 6, 7, 0, 3]),
  (1108, [3, 4, 5, 6, 1, 2]),
  (1108, [3, 4, 5, 7, 1, 2]),
  (1108, [3, 4, 6, 7, 1, 2]),
  (3, [3, 1, 2, 5, 6, 7]),
  (11, [4, 5, 6, 7, 1, 2]),
  (1100, [4, 1, 3, 5, 6, 7]),
  (1100, [4, 2, 3, 5, 6, 7])
]
theorem tagsOK208_6 : checkFootprintTags host208 6 tags208_6 = true := by decide +kernel
theorem tagLabelsOK208_6 : checkTagLabels models6 tags208_6 = true := by decide +kernel

theorem valueTagged208_0 : bTagged0 host208 tags208_4 tags208_5 tags208_6 = -11822170505472000000000000 := by decide +kernel
theorem valueTagged208_1 : bTagged1 host208 tags208_4 tags208_5 tags208_6 = 743681163264000000000000 := by decide +kernel
theorem valueTagged208_2 : bTagged2 host208 tags208_4 tags208_5 tags208_6 = 5262257145600000000000000 := by decide +kernel
theorem valueTagged208_3 : bTagged3 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_4 : bTagged4 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_5 : bTagged5 host208 tags208_4 tags208_5 tags208_6 = -615619177379715550464000 := by decide +kernel
theorem valueTagged208_6 : bTagged6 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_7 : bTagged7 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_8 : bTagged8 host208 tags208_4 tags208_5 tags208_6 = -87129556175112032831961600 := by decide +kernel
theorem valueTagged208_9 : bTagged9 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_10 : bTagged10 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_11 : bTagged11 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_12 : bTagged12 host208 tags208_4 tags208_5 tags208_6 = 50638296053582394368832000 := by decide +kernel
theorem valueTagged208_13 : bTagged13 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_14 : bTagged14 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_15 : bTagged15 host208 tags208_4 tags208_5 tags208_6 = 38983784277879427116902400 := by decide +kernel
theorem valueTagged208_16 : bTagged16 host208 tags208_4 tags208_5 tags208_6 = 0 := by decide +kernel
theorem valueTagged208_17 : bTagged17 host208 tags208_4 tags208_5 tags208_6 = -801173078360764679454720 := by decide +kernel
theorem valueTagged208_18 : bTagged18 host208 tags208_4 tags208_5 tags208_6 = 5283495928645930170892800 := by decide +kernel
theorem valueTagged208_19 : bTagged19 host208 tags208_4 tags208_5 tags208_6 = -601153059821205394379520 := by decide +kernel
end Erdos23Certificate103R1H8Core
