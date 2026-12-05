import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags116_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (3, [0, 5, 6, 3]),
  (1, [0, 5, 3, 7]),
  (1, [0, 6, 3, 7]),
  (3, [0, 5, 6, 4]),
  (1, [0, 5, 4, 7]),
  (1, [0, 6, 4, 7]),
  (3, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK116_4 : checkFootprintTags host116 4 tags116_4 = true := by decide +kernel
theorem tagLabelsOK116_4 : checkTagLabels models4 tags116_4 = true := by decide +kernel

def tags116_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (75, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (86, [0, 3, 1, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (11, [0, 1, 5, 6, 4]),
  (3, [0, 1, 5, 4, 7]),
  (3, [0, 1, 6, 4, 7]),
  (11, [0, 1, 5, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (11, [0, 2, 5, 6, 3]),
  (3, [0, 2, 5, 3, 7]),
  (3, [0, 2, 6, 3, 7]),
  (77, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (76, [0, 3, 4, 5, 6]),
  (12, [0, 3, 4, 5, 7]),
  (12, [0, 3, 4, 6, 7]),
  (3, [0, 5, 6, 3, 7]),
  (3, [0, 5, 6, 4, 7]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (1, [1, 3, 2, 5, 6]),
  (1, [1, 3, 2, 5, 7]),
  (1, [1, 3, 2, 6, 7]),
  (1, [2, 4, 1, 5, 6]),
  (1, [2, 4, 1, 5, 7]),
  (1, [2, 4, 1, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [3, 1, 4, 5, 6]),
  (3, [3, 1, 4, 5, 7]),
  (3, [3, 1, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (3, [4, 2, 3, 5, 6]),
  (3, [4, 2, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK116_5 : checkFootprintTags host116 5 tags116_5 = true := by decide +kernel
theorem tagLabelsOK116_5 : checkTagLabels models5 tags116_5 = true := by decide +kernel

def tags116_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1101, [0, 1, 3, 2, 5, 6]),
  (77, [0, 1, 3, 2, 5, 7]),
  (77, [0, 1, 3, 2, 6, 7]),
  (1101, [0, 2, 4, 1, 5, 6]),
  (77, [0, 2, 4, 1, 5, 7]),
  (77, [0, 2, 4, 1, 6, 7]),
  (75, [0, 1, 2, 5, 6, 7]),
  (1110, [0, 3, 1, 4, 5, 6]),
  (86, [0, 3, 1, 4, 5, 7]),
  (86, [0, 3, 1, 4, 6, 7]),
  (77, [0, 1, 3, 5, 6, 7]),
  (11, [0, 1, 5, 6, 4, 7]),
  (1110, [0, 4, 2, 3, 5, 6]),
  (86, [0, 4, 2, 3, 5, 7]),
  (86, [0, 4, 2, 3, 6, 7]),
  (11, [0, 2, 5, 6, 3, 7]),
  (77, [0, 2, 4, 5, 6, 7]),
  (76, [0, 3, 4, 5, 6, 7]),
  (13, [3, 4, 2, 1, 5, 6]),
  (13, [3, 4, 2, 1, 5, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (1, [1, 3, 2, 5, 6, 7]),
  (1, [2, 4, 1, 5, 6, 7]),
  (3, [3, 1, 4, 5, 6, 7]),
  (3, [4, 2, 3, 5, 6, 7])
]
theorem tagsOK116_6 : checkFootprintTags host116 6 tags116_6 = true := by decide +kernel
theorem tagLabelsOK116_6 : checkTagLabels models6 tags116_6 = true := by decide +kernel

theorem valueTagged116_0 : bTagged0 host116 tags116_4 tags116_5 tags116_6 = -9282549159936000000000000 := by decide +kernel
theorem valueTagged116_1 : bTagged1 host116 tags116_4 tags116_5 tags116_6 = -6600720384000000000000 := by decide +kernel
theorem valueTagged116_2 : bTagged2 host116 tags116_4 tags116_5 tags116_6 = 251516439840000000000000 := by decide +kernel
theorem valueTagged116_3 : bTagged3 host116 tags116_4 tags116_5 tags116_6 = 0 := by decide +kernel
theorem valueTagged116_4 : bTagged4 host116 tags116_4 tags116_5 tags116_6 = 0 := by decide +kernel
theorem valueTagged116_5 : bTagged5 host116 tags116_4 tags116_5 tags116_6 = 1832844112598002444320000 := by decide +kernel
theorem valueTagged116_6 : bTagged6 host116 tags116_4 tags116_5 tags116_6 = -1558506714539399384371200 := by decide +kernel
theorem valueTagged116_7 : bTagged7 host116 tags116_4 tags116_5 tags116_6 = 148786016245392093235200 := by decide +kernel
theorem valueTagged116_8 : bTagged8 host116 tags116_4 tags116_5 tags116_6 = 0 := by decide +kernel
theorem valueTagged116_9 : bTagged9 host116 tags116_4 tags116_5 tags116_6 = 0 := by decide +kernel
theorem valueTagged116_10 : bTagged10 host116 tags116_4 tags116_5 tags116_6 = 0 := by decide +kernel
theorem valueTagged116_11 : bTagged11 host116 tags116_4 tags116_5 tags116_6 = 8613404411254273266243840 := by decide +kernel
theorem valueTagged116_12 : bTagged12 host116 tags116_4 tags116_5 tags116_6 = 0 := by decide +kernel
theorem valueTagged116_13 : bTagged13 host116 tags116_4 tags116_5 tags116_6 = 0 := by decide +kernel
theorem valueTagged116_14 : bTagged14 host116 tags116_4 tags116_5 tags116_6 = 1051201818257860436025600 := by decide +kernel
theorem valueTagged116_15 : bTagged15 host116 tags116_4 tags116_5 tags116_6 = 0 := by decide +kernel
theorem valueTagged116_16 : bTagged16 host116 tags116_4 tags116_5 tags116_6 = -1548115943375167214630400 := by decide +kernel
theorem valueTagged116_17 : bTagged17 host116 tags116_4 tags116_5 tags116_6 = -651232608877452837555840 := by decide +kernel
theorem valueTagged116_18 : bTagged18 host116 tags116_4 tags116_5 tags116_6 = 89709483588547547963520 := by decide +kernel
theorem valueTagged116_19 : bTagged19 host116 tags116_4 tags116_5 tags116_6 = 1001439761783466320597760 := by decide +kernel
end Erdos23Certificate103R1H8Core
