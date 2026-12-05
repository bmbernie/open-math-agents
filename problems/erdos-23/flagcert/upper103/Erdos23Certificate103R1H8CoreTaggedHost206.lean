import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags206_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (12, [0, 4, 5, 1]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (3, [0, 1, 6, 5]),
  (1, [0, 1, 5, 7]),
  (13, [0, 6, 7, 1]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (12, [0, 4, 5, 2]),
  (3, [0, 2, 6, 4]),
  (1, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (13, [0, 6, 7, 2]),
  (1, [4, 5, 0, 3]),
  (1, [0, 6, 3, 4]),
  (0, [0, 3, 4, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 7, 3]),
  (12, [0, 4, 5, 6]),
  (1, [4, 5, 0, 7]),
  (3, [6, 0, 7, 4]),
  (3, [6, 0, 7, 5]),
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
theorem tagsOK206_4 : checkFootprintTags host206 4 tags206_4 = true := by decide +kernel
theorem tagLabelsOK206_4 : checkTagLabels models4 tags206_4 = true := by decide +kernel

def tags206_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 6, 4]),
  (3, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 6, 5]),
  (3, [0, 1, 2, 5, 7]),
  (77, [0, 6, 7, 1, 2]),
  (76, [1, 4, 5, 0, 3]),
  (13, [0, 1, 3, 6, 4]),
  (3, [1, 0, 3, 4, 7]),
  (13, [0, 1, 3, 6, 5]),
  (3, [1, 0, 3, 5, 7]),
  (86, [1, 6, 0, 7, 3]),
  (76, [0, 4, 5, 1, 6]),
  (12, [0, 4, 5, 1, 7]),
  (13, [0, 6, 7, 1, 4]),
  (13, [0, 6, 7, 1, 5]),
  (76, [2, 4, 5, 0, 3]),
  (13, [0, 2, 3, 6, 4]),
  (3, [2, 0, 3, 4, 7]),
  (13, [0, 2, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (86, [2, 6, 0, 7, 3]),
  (76, [0, 4, 5, 2, 6]),
  (12, [0, 4, 5, 2, 7]),
  (13, [0, 6, 7, 2, 4]),
  (13, [0, 6, 7, 2, 5]),
  (12, [0, 4, 5, 6, 3]),
  (1, [4, 5, 0, 3, 7]),
  (3, [6, 0, 7, 3, 4]),
  (3, [6, 0, 7, 3, 5]),
  (76, [6, 4, 5, 0, 7]),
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
theorem tagsOK206_5 : checkFootprintTags host206 5 tags206_5 = true := by decide +kernel
theorem tagLabelsOK206_5 : checkTagLabels models5 tags206_5 = true := by decide +kernel

def tags206_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 6, 4]),
  (30, [0, 3, 1, 2, 4, 7]),
  (94, [0, 3, 1, 2, 6, 5]),
  (30, [0, 3, 1, 2, 5, 7]),
  (3298, [0, 3, 6, 7, 1, 2]),
  (1100, [0, 4, 5, 1, 2, 6]),
  (76, [0, 4, 5, 1, 2, 7]),
  (77, [0, 6, 7, 1, 2, 4]),
  (77, [0, 6, 7, 1, 2, 5]),
  (1185, [0, 1, 4, 5, 3, 6]),
  (76, [1, 4, 5, 0, 3, 7]),
  (86, [1, 6, 0, 7, 3, 4]),
  (86, [1, 6, 0, 7, 3, 5]),
  (1185, [0, 6, 4, 5, 7, 1]),
  (1185, [0, 2, 4, 5, 3, 6]),
  (76, [2, 4, 5, 0, 3, 7]),
  (86, [2, 6, 0, 7, 3, 4]),
  (86, [2, 6, 0, 7, 3, 5]),
  (1185, [0, 6, 4, 5, 7, 2]),
  (76, [6, 4, 5, 0, 7, 3]),
  (76, [3, 4, 5, 1, 2, 6]),
  (76, [3, 4, 5, 1, 2, 7]),
  (76, [3, 6, 7, 1, 2, 4]),
  (76, [3, 6, 7, 1, 2, 5]),
  (12, [4, 6, 7, 5, 1, 2]),
  (1184, [1, 4, 6, 7, 5, 3]),
  (1184, [2, 4, 6, 7, 5, 3])
]
theorem tagsOK206_6 : checkFootprintTags host206 6 tags206_6 = true := by decide +kernel
theorem tagLabelsOK206_6 : checkTagLabels models6 tags206_6 = true := by decide +kernel

theorem valueTagged206_0 : bTagged0 host206 tags206_4 tags206_5 tags206_6 = -13300559991590400000000000 := by decide +kernel
theorem valueTagged206_1 : bTagged1 host206 tags206_4 tags206_5 tags206_6 = 0 := by decide +kernel
theorem valueTagged206_2 : bTagged2 host206 tags206_4 tags206_5 tags206_6 = 261068014656000000000000 := by decide +kernel
theorem valueTagged206_3 : bTagged3 host206 tags206_4 tags206_5 tags206_6 = 0 := by decide +kernel
theorem valueTagged206_4 : bTagged4 host206 tags206_4 tags206_5 tags206_6 = 0 := by decide +kernel
theorem valueTagged206_5 : bTagged5 host206 tags206_4 tags206_5 tags206_6 = 0 := by decide +kernel
theorem valueTagged206_6 : bTagged6 host206 tags206_4 tags206_5 tags206_6 = -31969037695022466625555200 := by decide +kernel
theorem valueTagged206_7 : bTagged7 host206 tags206_4 tags206_5 tags206_6 = 2320684253112299813395200 := by decide +kernel
theorem valueTagged206_8 : bTagged8 host206 tags206_4 tags206_5 tags206_6 = 0 := by decide +kernel
theorem valueTagged206_9 : bTagged9 host206 tags206_4 tags206_5 tags206_6 = 1041915872061394155993600 := by decide +kernel
theorem valueTagged206_10 : bTagged10 host206 tags206_4 tags206_5 tags206_6 = 0 := by decide +kernel
theorem valueTagged206_11 : bTagged11 host206 tags206_4 tags206_5 tags206_6 = 0 := by decide +kernel
theorem valueTagged206_12 : bTagged12 host206 tags206_4 tags206_5 tags206_6 = 23326403085420860091916800 := by decide +kernel
theorem valueTagged206_13 : bTagged13 host206 tags206_4 tags206_5 tags206_6 = 0 := by decide +kernel
theorem valueTagged206_14 : bTagged14 host206 tags206_4 tags206_5 tags206_6 = 0 := by decide +kernel
theorem valueTagged206_15 : bTagged15 host206 tags206_4 tags206_5 tags206_6 = -2491337147769144322387200 := by decide +kernel
theorem valueTagged206_16 : bTagged16 host206 tags206_4 tags206_5 tags206_6 = 17284792288275386921126400 := by decide +kernel
theorem valueTagged206_17 : bTagged17 host206 tags206_4 tags206_5 tags206_6 = 29377971030416372193600 := by decide +kernel
theorem valueTagged206_18 : bTagged18 host206 tags206_4 tags206_5 tags206_6 = 3228256158955337880918720 := by decide +kernel
theorem valueTagged206_19 : bTagged19 host206 tags206_4 tags206_5 tags206_6 = 210285700190207856654720 := by decide +kernel
end Erdos23Certificate103R1H8Core
