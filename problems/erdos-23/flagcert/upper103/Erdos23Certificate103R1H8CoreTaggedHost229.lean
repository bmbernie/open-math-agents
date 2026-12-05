import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags229_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (13, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (13, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [0, 5, 3, 6]),
  (3, [5, 0, 7, 3]),
  (0, [0, 3, 6, 7]),
  (13, [0, 4, 6, 5]),
  (13, [0, 5, 7, 4]),
  (3, [4, 0, 6, 7]),
  (3, [5, 0, 7, 6]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (1, [4, 6, 1, 5]),
  (1, [5, 7, 1, 4]),
  (1, [4, 6, 1, 7]),
  (1, [5, 7, 1, 6]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (1, [4, 6, 2, 5]),
  (1, [5, 7, 2, 4]),
  (1, [4, 6, 2, 7]),
  (1, [5, 7, 2, 6]),
  (1, [4, 6, 3, 5]),
  (1, [5, 7, 3, 4]),
  (1, [4, 6, 3, 7]),
  (1, [5, 7, 3, 6]),
  (12, [4, 5, 7, 6])
]
theorem tagsOK229_4 : checkFootprintTags host229 4 tags229_4 = true := by decide +kernel
theorem tagLabelsOK229_4 : checkTagLabels models4 tags229_4 = true := by decide +kernel

def tags229_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 5, 6]),
  (77, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (13, [0, 1, 3, 5, 6]),
  (86, [1, 5, 0, 7, 3]),
  (3, [1, 0, 3, 6, 7]),
  (77, [0, 4, 6, 1, 5]),
  (77, [0, 5, 7, 1, 4]),
  (13, [0, 4, 6, 1, 7]),
  (13, [0, 5, 7, 1, 6]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (86, [2, 5, 0, 7, 3]),
  (3, [2, 0, 3, 6, 7]),
  (77, [0, 4, 6, 2, 5]),
  (77, [0, 5, 7, 2, 4]),
  (13, [0, 4, 6, 2, 7]),
  (13, [0, 5, 7, 2, 6]),
  (13, [0, 4, 6, 5, 3]),
  (13, [0, 5, 7, 4, 3]),
  (3, [4, 0, 6, 3, 7]),
  (3, [5, 0, 7, 3, 6]),
  (86, [4, 5, 0, 7, 6]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (76, [3, 5, 7, 1, 2]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 6, 1, 2, 5]),
  (1, [5, 7, 1, 2, 4]),
  (1, [4, 6, 1, 2, 7]),
  (1, [5, 7, 1, 2, 6]),
  (12, [1, 4, 6, 3, 5]),
  (12, [1, 5, 7, 3, 4]),
  (12, [1, 4, 6, 3, 7]),
  (12, [1, 5, 7, 3, 6]),
  (12, [4, 5, 7, 6, 1]),
  (12, [2, 4, 6, 3, 5]),
  (12, [2, 5, 7, 3, 4]),
  (12, [2, 4, 6, 3, 7]),
  (12, [2, 5, 7, 3, 6]),
  (12, [4, 5, 7, 6, 2]),
  (12, [4, 5, 7, 6, 3])
]
theorem tagsOK229_5 : checkFootprintTags host229 5 tags229_5 = true := by decide +kernel
theorem tagLabelsOK229_5 : checkTagLabels models5 tags229_5 = true := by decide +kernel

def tags229_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [0, 3, 1, 2, 5, 6]),
  (3298, [0, 3, 5, 7, 1, 2]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1101, [0, 4, 6, 1, 2, 5]),
  (1101, [0, 5, 7, 1, 2, 4]),
  (77, [0, 4, 6, 1, 2, 7]),
  (77, [0, 5, 7, 1, 2, 6]),
  (1187, [0, 1, 4, 6, 3, 5]),
  (1187, [0, 1, 5, 7, 3, 4]),
  (86, [1, 4, 0, 6, 3, 7]),
  (86, [1, 5, 0, 7, 3, 6]),
  (1187, [0, 4, 5, 7, 6, 1]),
  (1187, [0, 2, 4, 6, 3, 5]),
  (1187, [0, 2, 5, 7, 3, 4]),
  (86, [2, 4, 0, 6, 3, 7]),
  (86, [2, 5, 0, 7, 3, 6]),
  (1187, [0, 4, 5, 7, 6, 2]),
  (86, [4, 5, 0, 7, 6, 3]),
  (76, [3, 4, 6, 1, 2, 5]),
  (76, [3, 5, 7, 1, 2, 4]),
  (76, [3, 4, 6, 1, 2, 7]),
  (76, [3, 5, 7, 1, 2, 6]),
  (12, [4, 5, 7, 6, 1, 2]),
  (1184, [1, 4, 5, 7, 6, 3]),
  (1184, [2, 4, 5, 7, 6, 3])
]
theorem tagsOK229_6 : checkFootprintTags host229 6 tags229_6 = true := by decide +kernel
theorem tagLabelsOK229_6 : checkTagLabels models6 tags229_6 = true := by decide +kernel

theorem valueTagged229_0 : bTagged0 host229 tags229_4 tags229_5 tags229_6 = -3280700508595200000000000 := by decide +kernel
theorem valueTagged229_1 : bTagged1 host229 tags229_4 tags229_5 tags229_6 = 0 := by decide +kernel
theorem valueTagged229_2 : bTagged2 host229 tags229_4 tags229_5 tags229_6 = 975333719616000000000000 := by decide +kernel
theorem valueTagged229_3 : bTagged3 host229 tags229_4 tags229_5 tags229_6 = 0 := by decide +kernel
theorem valueTagged229_4 : bTagged4 host229 tags229_4 tags229_5 tags229_6 = 0 := by decide +kernel
theorem valueTagged229_5 : bTagged5 host229 tags229_4 tags229_5 tags229_6 = 0 := by decide +kernel
theorem valueTagged229_6 : bTagged6 host229 tags229_4 tags229_5 tags229_6 = -9553248589774950871372800 := by decide +kernel
theorem valueTagged229_7 : bTagged7 host229 tags229_4 tags229_5 tags229_6 = 13217394737151169508505600 := by decide +kernel
theorem valueTagged229_8 : bTagged8 host229 tags229_4 tags229_5 tags229_6 = 1133220107414890218470400 := by decide +kernel
theorem valueTagged229_9 : bTagged9 host229 tags229_4 tags229_5 tags229_6 = -8231542076846827552032000 := by decide +kernel
theorem valueTagged229_10 : bTagged10 host229 tags229_4 tags229_5 tags229_6 = 0 := by decide +kernel
theorem valueTagged229_11 : bTagged11 host229 tags229_4 tags229_5 tags229_6 = 0 := by decide +kernel
theorem valueTagged229_12 : bTagged12 host229 tags229_4 tags229_5 tags229_6 = 6311033393849954339616000 := by decide +kernel
theorem valueTagged229_13 : bTagged13 host229 tags229_4 tags229_5 tags229_6 = 0 := by decide +kernel
theorem valueTagged229_14 : bTagged14 host229 tags229_4 tags229_5 tags229_6 = 0 := by decide +kernel
theorem valueTagged229_15 : bTagged15 host229 tags229_4 tags229_5 tags229_6 = 6628239094744218844224000 := by decide +kernel
theorem valueTagged229_16 : bTagged16 host229 tags229_4 tags229_5 tags229_6 = -7705389592343471610700800 := by decide +kernel
theorem valueTagged229_17 : bTagged17 host229 tags229_4 tags229_5 tags229_6 = -725790342720841872718080 := by decide +kernel
theorem valueTagged229_18 : bTagged18 host229 tags229_4 tags229_5 tags229_6 = 1536344031928394349767040 := by decide +kernel
theorem valueTagged229_19 : bTagged19 host229 tags229_4 tags229_5 tags229_6 = -363090103959344271146880 := by decide +kernel
end Erdos23Certificate103R1H8Core
