import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags312_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 5, 6, 1]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 6, 7]),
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
theorem tagsOK312_4 : checkFootprintTags host312 4 tags312_4 = true := by decide +kernel
theorem tagLabelsOK312_4 : checkTagLabels models4 tags312_4 = true := by decide +kernel

def tags312_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (77, [0, 5, 6, 1, 2]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (86, [1, 5, 0, 6, 3]),
  (13, [0, 1, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (86, [1, 5, 0, 6, 4]),
  (13, [0, 1, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (13, [0, 5, 6, 1, 7]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (86, [2, 5, 0, 6, 3]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (86, [2, 5, 0, 6, 4]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (13, [0, 5, 6, 2, 7]),
  (3, [5, 0, 6, 3, 4]),
  (1, [0, 5, 3, 4, 7]),
  (0, [0, 3, 4, 6, 7]),
  (3, [5, 0, 6, 3, 7]),
  (3, [5, 0, 6, 4, 7]),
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
theorem tagsOK312_5 : checkFootprintTags host312 5 tags312_5 = true := by decide +kernel
theorem tagLabelsOK312_5 : checkTagLabels models5 tags312_5 = true := by decide +kernel

def tags312_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (94, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (3298, [0, 4, 5, 6, 1, 2]),
  (94, [0, 4, 1, 2, 5, 7]),
  (30, [0, 4, 1, 2, 6, 7]),
  (77, [0, 5, 6, 1, 2, 7]),
  (1110, [1, 5, 0, 6, 3, 4]),
  (77, [1, 0, 5, 3, 4, 7]),
  (11, [1, 0, 3, 4, 6, 7]),
  (86, [1, 5, 0, 6, 3, 7]),
  (86, [1, 5, 0, 6, 4, 7]),
  (1110, [2, 5, 0, 6, 3, 4]),
  (77, [2, 0, 5, 3, 4, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (86, [2, 5, 0, 6, 3, 7]),
  (86, [2, 5, 0, 6, 4, 7]),
  (3, [5, 0, 6, 3, 4, 7]),
  (3296, [1, 2, 5, 6, 3, 4]),
  (30, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (76, [3, 5, 6, 1, 2, 7]),
  (76, [4, 5, 6, 1, 2, 7]),
  (76, [1, 5, 6, 3, 4, 7]),
  (76, [2, 5, 6, 3, 4, 7])
]
theorem tagsOK312_6 : checkFootprintTags host312 6 tags312_6 = true := by decide +kernel
theorem tagLabelsOK312_6 : checkTagLabels models6 tags312_6 = true := by decide +kernel

theorem valueTagged312_0 : bTagged0 host312 tags312_4 tags312_5 tags312_6 = 165675045772800000000000 := by decide +kernel
theorem valueTagged312_1 : bTagged1 host312 tags312_4 tags312_5 tags312_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged312_2 : bTagged2 host312 tags312_4 tags312_5 tags312_6 = 1218452837376000000000000 := by decide +kernel
theorem valueTagged312_3 : bTagged3 host312 tags312_4 tags312_5 tags312_6 = 699515176986176705364480 := by decide +kernel
theorem valueTagged312_4 : bTagged4 host312 tags312_4 tags312_5 tags312_6 = 0 := by decide +kernel
theorem valueTagged312_5 : bTagged5 host312 tags312_4 tags312_5 tags312_6 = -202452089274233028556800 := by decide +kernel
theorem valueTagged312_6 : bTagged6 host312 tags312_4 tags312_5 tags312_6 = -3785775852043903650048000 := by decide +kernel
theorem valueTagged312_7 : bTagged7 host312 tags312_4 tags312_5 tags312_6 = -1894568945277792629376000 := by decide +kernel
theorem valueTagged312_8 : bTagged8 host312 tags312_4 tags312_5 tags312_6 = 0 := by decide +kernel
theorem valueTagged312_9 : bTagged9 host312 tags312_4 tags312_5 tags312_6 = 0 := by decide +kernel
theorem valueTagged312_10 : bTagged10 host312 tags312_4 tags312_5 tags312_6 = 8749817806179973871174400 := by decide +kernel
theorem valueTagged312_11 : bTagged11 host312 tags312_4 tags312_5 tags312_6 = 0 := by decide +kernel
theorem valueTagged312_12 : bTagged12 host312 tags312_4 tags312_5 tags312_6 = -5989977857431175376326400 := by decide +kernel
theorem valueTagged312_13 : bTagged13 host312 tags312_4 tags312_5 tags312_6 = 0 := by decide +kernel
theorem valueTagged312_14 : bTagged14 host312 tags312_4 tags312_5 tags312_6 = 0 := by decide +kernel
theorem valueTagged312_15 : bTagged15 host312 tags312_4 tags312_5 tags312_6 = -4813200573030683971084800 := by decide +kernel
theorem valueTagged312_16 : bTagged16 host312 tags312_4 tags312_5 tags312_6 = -3428828497104338189145600 := by decide +kernel
theorem valueTagged312_17 : bTagged17 host312 tags312_4 tags312_5 tags312_6 = 562147728680840209114560 := by decide +kernel
theorem valueTagged312_18 : bTagged18 host312 tags312_4 tags312_5 tags312_6 = 4783170142209164135099520 := by decide +kernel
theorem valueTagged312_19 : bTagged19 host312 tags312_4 tags312_5 tags312_6 = 3549989913253271799329280 := by decide +kernel
end Erdos23Certificate103R1H8Core
