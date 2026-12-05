import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags293_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (12, [0, 5, 6, 1]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (12, [0, 5, 6, 2]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [5, 6, 0, 3]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (1, [5, 6, 0, 4]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (1, [5, 6, 0, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (12, [1, 5, 6, 4]),
  (1, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [5, 6, 1, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [5, 6, 2, 7]),
  (1, [5, 6, 3, 4]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK293_4 : checkFootprintTags host293 4 tags293_4 = true := by decide +kernel
theorem tagLabelsOK293_4 : checkTagLabels models4 tags293_4 = true := by decide +kernel

def tags293_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (30, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (76, [0, 5, 6, 1, 2]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (11, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (76, [1, 5, 6, 0, 3]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (76, [1, 5, 6, 0, 4]),
  (3, [1, 0, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (12, [0, 5, 6, 1, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (76, [2, 5, 6, 0, 3]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (76, [2, 5, 6, 0, 4]),
  (3, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (12, [0, 5, 6, 2, 7]),
  (1, [5, 6, 0, 3, 4]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (1, [5, 6, 0, 3, 7]),
  (1, [5, 6, 0, 4, 7]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (76, [4, 5, 6, 1, 2]),
  (3, [4, 1, 2, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (1, [5, 6, 1, 2, 7]),
  (76, [1, 5, 6, 3, 4]),
  (3, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (12, [1, 5, 6, 3, 7]),
  (12, [1, 5, 6, 4, 7]),
  (76, [2, 5, 6, 3, 4]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (12, [2, 5, 6, 3, 7]),
  (12, [2, 5, 6, 4, 7]),
  (1, [5, 6, 3, 4, 7])
]
theorem tagsOK293_5 : checkFootprintTags host293 5 tags293_5 = true := by decide +kernel
theorem tagLabelsOK293_5 : checkTagLabels models5 tags293_5 = true := by decide +kernel

def tags293_6 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3296, [0, 3, 5, 6, 1, 2]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (3296, [0, 4, 5, 6, 1, 2]),
  (30, [0, 4, 1, 2, 5, 7]),
  (30, [0, 4, 1, 2, 6, 7]),
  (76, [0, 5, 6, 1, 2, 7]),
  (1100, [1, 5, 6, 0, 3, 4]),
  (11, [1, 0, 3, 4, 5, 7]),
  (11, [1, 0, 3, 4, 6, 7]),
  (76, [1, 5, 6, 0, 3, 7]),
  (76, [1, 5, 6, 0, 4, 7]),
  (1100, [2, 5, 6, 0, 3, 4]),
  (11, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (76, [2, 5, 6, 0, 3, 7]),
  (76, [2, 5, 6, 0, 4, 7]),
  (1, [5, 6, 0, 3, 4, 7]),
  (3296, [1, 2, 5, 6, 3, 4]),
  (30, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (76, [3, 5, 6, 1, 2, 7]),
  (76, [4, 5, 6, 1, 2, 7]),
  (76, [1, 5, 6, 3, 4, 7]),
  (76, [2, 5, 6, 3, 4, 7])
]
theorem tagsOK293_6 : checkFootprintTags host293 6 tags293_6 = true := by decide +kernel
theorem tagLabelsOK293_6 : checkTagLabels models6 tags293_6 = true := by decide +kernel

theorem valueTagged293_0 : bTagged0 host293 tags293_4 tags293_5 tags293_6 = -4315383889689600000000000 := by decide +kernel
theorem valueTagged293_1 : bTagged1 host293 tags293_4 tags293_5 tags293_6 = 743681163264000000000000 := by decide +kernel
theorem valueTagged293_2 : bTagged2 host293 tags293_4 tags293_5 tags293_6 = 2176135285824000000000000 := by decide +kernel
theorem valueTagged293_3 : bTagged3 host293 tags293_4 tags293_5 tags293_6 = 852207695567660680080000 := by decide +kernel
theorem valueTagged293_4 : bTagged4 host293 tags293_4 tags293_5 tags293_6 = 0 := by decide +kernel
theorem valueTagged293_5 : bTagged5 host293 tags293_4 tags293_5 tags293_6 = -1162473690101091718118400 := by decide +kernel
theorem valueTagged293_6 : bTagged6 host293 tags293_4 tags293_5 tags293_6 = 17690856189379611034118400 := by decide +kernel
theorem valueTagged293_7 : bTagged7 host293 tags293_4 tags293_5 tags293_6 = 0 := by decide +kernel
theorem valueTagged293_8 : bTagged8 host293 tags293_4 tags293_5 tags293_6 = 0 := by decide +kernel
theorem valueTagged293_9 : bTagged9 host293 tags293_4 tags293_5 tags293_6 = 0 := by decide +kernel
theorem valueTagged293_10 : bTagged10 host293 tags293_4 tags293_5 tags293_6 = 12529858157736902051558400 := by decide +kernel
theorem valueTagged293_11 : bTagged11 host293 tags293_4 tags293_5 tags293_6 = 0 := by decide +kernel
theorem valueTagged293_12 : bTagged12 host293 tags293_4 tags293_5 tags293_6 = -26172314013507376082918400 := by decide +kernel
theorem valueTagged293_13 : bTagged13 host293 tags293_4 tags293_5 tags293_6 = 0 := by decide +kernel
theorem valueTagged293_14 : bTagged14 host293 tags293_4 tags293_5 tags293_6 = 1979657582615055837244800 := by decide +kernel
theorem valueTagged293_15 : bTagged15 host293 tags293_4 tags293_5 tags293_6 = -16213693861209660106118400 := by decide +kernel
theorem valueTagged293_16 : bTagged16 host293 tags293_4 tags293_5 tags293_6 = 0 := by decide +kernel
theorem valueTagged293_17 : bTagged17 host293 tags293_4 tags293_5 tags293_6 = 0 := by decide +kernel
theorem valueTagged293_18 : bTagged18 host293 tags293_4 tags293_5 tags293_6 = 8406402219983245697971200 := by decide +kernel
theorem valueTagged293_19 : bTagged19 host293 tags293_4 tags293_5 tags293_6 = 3426923633163293244919680 := by decide +kernel
end Erdos23Certificate103R1H8Core
