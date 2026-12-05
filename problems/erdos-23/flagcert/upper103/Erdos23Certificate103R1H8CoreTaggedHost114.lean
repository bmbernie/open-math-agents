import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags114_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (1, [0, 1, 4, 5]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (12, [0, 5, 6, 1]),
  (12, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (1, [0, 2, 3, 5]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (12, [0, 5, 6, 2]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (1, [5, 6, 0, 3]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (1, [5, 6, 0, 4]),
  (1, [5, 7, 0, 4]),
  (0, [0, 4, 6, 7]),
  (3, [5, 6, 7, 0]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (1, [5, 6, 1, 2]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (12, [1, 5, 6, 3]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (1, [5, 6, 1, 4]),
  (1, [5, 7, 1, 4]),
  (0, [1, 4, 6, 7]),
  (3, [5, 6, 7, 1]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (1, [5, 7, 2, 3]),
  (0, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 6, 7, 2]),
  (12, [3, 5, 6, 4]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK114_4 : checkFootprintTags host114 4 tags114_4 = true := by decide +kernel
theorem tagLabelsOK114_4 : checkTagLabels models4 tags114_4 = true := by decide +kernel

def tags114_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (13, [0, 1, 3, 2, 5]),
  (13, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (13, [0, 2, 4, 1, 5]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (76, [0, 5, 6, 1, 2]),
  (76, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (13, [1, 3, 4, 0, 5]),
  (13, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (76, [1, 5, 6, 0, 3]),
  (76, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (12, [0, 5, 6, 1, 4]),
  (12, [0, 5, 7, 1, 4]),
  (1, [0, 1, 4, 6, 7]),
  (76, [5, 0, 1, 6, 7]),
  (13, [2, 4, 3, 0, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (12, [0, 5, 6, 2, 3]),
  (12, [0, 5, 7, 2, 3]),
  (1, [0, 2, 3, 6, 7]),
  (76, [2, 5, 6, 0, 4]),
  (76, [2, 5, 7, 0, 4]),
  (3, [2, 0, 4, 6, 7]),
  (76, [5, 0, 2, 6, 7]),
  (12, [3, 5, 6, 4, 0]),
  (12, [3, 5, 7, 4, 0]),
  (1, [3, 4, 0, 6, 7]),
  (3, [5, 6, 7, 0, 3]),
  (3, [5, 6, 7, 0, 4]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (12, [1, 5, 6, 3, 2]),
  (12, [1, 5, 7, 3, 2]),
  (1, [1, 3, 2, 6, 7]),
  (12, [2, 5, 6, 4, 1]),
  (12, [2, 5, 7, 4, 1]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 6, 7, 1, 2]),
  (76, [3, 5, 6, 1, 4]),
  (76, [3, 5, 7, 1, 4]),
  (3, [3, 1, 4, 6, 7]),
  (76, [5, 1, 3, 6, 7]),
  (3, [5, 6, 7, 1, 4]),
  (76, [4, 5, 6, 2, 3]),
  (76, [4, 5, 7, 2, 3]),
  (3, [4, 2, 3, 6, 7]),
  (3, [5, 6, 7, 2, 3]),
  (76, [5, 2, 4, 6, 7]),
  (76, [5, 3, 4, 6, 7])
]
theorem tagsOK114_5 : checkFootprintTags host114 5 tags114_5 = true := by decide +kernel
theorem tagLabelsOK114_5 : checkTagLabels models5 tags114_5 = true := by decide +kernel

def tags114_6 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1, 5]),
  (236, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1185, [0, 1, 5, 6, 3, 2]),
  (1185, [0, 1, 5, 7, 3, 2]),
  (13, [0, 1, 3, 2, 6, 7]),
  (1185, [0, 2, 5, 6, 4, 1]),
  (1185, [0, 2, 5, 7, 4, 1]),
  (13, [0, 2, 4, 1, 6, 7]),
  (1108, [0, 5, 6, 7, 1, 2]),
  (1185, [1, 3, 5, 6, 4, 0]),
  (1185, [1, 3, 5, 7, 4, 0]),
  (13, [1, 3, 4, 0, 6, 7]),
  (1108, [1, 5, 6, 7, 0, 3]),
  (76, [5, 0, 1, 6, 7, 4]),
  (1185, [2, 4, 5, 6, 3, 0]),
  (1185, [2, 4, 5, 7, 3, 0]),
  (13, [2, 4, 3, 0, 6, 7]),
  (76, [5, 0, 2, 6, 7, 3]),
  (1108, [2, 5, 6, 7, 0, 4]),
  (76, [5, 3, 4, 6, 7, 0]),
  (1185, [3, 4, 5, 6, 2, 1]),
  (1185, [3, 4, 5, 7, 2, 1]),
  (13, [3, 4, 2, 1, 6, 7]),
  (76, [5, 1, 3, 6, 7, 2]),
  (76, [5, 2, 4, 6, 7, 1]),
  (1108, [3, 5, 6, 7, 1, 4]),
  (1108, [4, 5, 6, 7, 2, 3])
]
theorem tagsOK114_6 : checkFootprintTags host114 6 tags114_6 = true := by decide +kernel
theorem tagLabelsOK114_6 : checkTagLabels models6 tags114_6 = true := by decide +kernel

theorem valueTagged114_0 : bTagged0 host114 tags114_4 tags114_5 tags114_6 = -21675852070272000000000000 := by decide +kernel
theorem valueTagged114_1 : bTagged1 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_2 : bTagged2 host114 tags114_4 tags114_5 tags114_6 = -1686021677760000000000000 := by decide +kernel
theorem valueTagged114_3 : bTagged3 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_4 : bTagged4 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_5 : bTagged5 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_6 : bTagged6 host114 tags114_4 tags114_5 tags114_6 = -62618409280193459977728000 := by decide +kernel
theorem valueTagged114_7 : bTagged7 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_8 : bTagged8 host114 tags114_4 tags114_5 tags114_6 = 201791564216677556077104000 := by decide +kernel
theorem valueTagged114_9 : bTagged9 host114 tags114_4 tags114_5 tags114_6 = -100103599671999254875872000 := by decide +kernel
theorem valueTagged114_10 : bTagged10 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_11 : bTagged11 host114 tags114_4 tags114_5 tags114_6 = -15119274003840000000000000 := by decide +kernel
theorem valueTagged114_12 : bTagged12 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_13 : bTagged13 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_14 : bTagged14 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_15 : bTagged15 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_16 : bTagged16 host114 tags114_4 tags114_5 tags114_6 = 0 := by decide +kernel
theorem valueTagged114_17 : bTagged17 host114 tags114_4 tags114_5 tags114_6 = -94096764516309948518400 := by decide +kernel
theorem valueTagged114_18 : bTagged18 host114 tags114_4 tags114_5 tags114_6 = -694946711653187562216000 := by decide +kernel
theorem valueTagged114_19 : bTagged19 host114 tags114_4 tags114_5 tags114_6 = 142332161133870260625600 := by decide +kernel
end Erdos23Certificate103R1H8Core
