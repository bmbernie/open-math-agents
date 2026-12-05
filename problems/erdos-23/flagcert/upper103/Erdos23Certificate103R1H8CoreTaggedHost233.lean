import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags233_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (13, [0, 1, 7, 4]),
  (13, [0, 5, 6, 1]),
  (13, [0, 1, 7, 5]),
  (3, [1, 0, 7, 6]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (30, [0, 6, 4, 5]),
  (3, [0, 4, 5, 7]),
  (3, [4, 0, 6, 7]),
  (3, [5, 0, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (1, [1, 7, 2, 4]),
  (1, [5, 6, 1, 2]),
  (1, [1, 7, 2, 5]),
  (1, [1, 7, 2, 6]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (3, [1, 3, 7, 4]),
  (12, [1, 5, 6, 3]),
  (3, [1, 3, 7, 5]),
  (3, [1, 3, 7, 6]),
  (3, [6, 4, 5, 1]),
  (1, [1, 7, 4, 5]),
  (12, [1, 4, 6, 7]),
  (12, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [6, 4, 5, 2]),
  (0, [2, 4, 5, 7]),
  (1, [4, 6, 2, 7]),
  (1, [5, 6, 2, 7]),
  (3, [6, 4, 5, 3]),
  (0, [3, 4, 5, 7]),
  (1, [4, 6, 3, 7]),
  (1, [5, 6, 3, 7]),
  (3, [6, 4, 5, 7])
]
theorem tagsOK233_4 : checkFootprintTags host233 4 tags233_4 = true := by decide +kernel
theorem tagLabelsOK233_4 : checkTagLabels models4 tags233_4 = true := by decide +kernel

def tags233_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (77, [0, 1, 7, 2, 4]),
  (77, [0, 5, 6, 1, 2]),
  (77, [0, 1, 7, 2, 5]),
  (13, [0, 1, 7, 2, 6]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (77, [1, 0, 4, 3, 7]),
  (86, [1, 5, 0, 6, 3]),
  (77, [1, 0, 5, 3, 7]),
  (11, [1, 0, 3, 7, 6]),
  (94, [0, 6, 4, 5, 1]),
  (77, [0, 1, 7, 4, 5]),
  (86, [1, 4, 0, 6, 7]),
  (86, [1, 5, 0, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (86, [2, 5, 0, 6, 3]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (94, [0, 6, 4, 5, 2]),
  (11, [0, 2, 4, 5, 7]),
  (13, [0, 4, 6, 2, 7]),
  (13, [0, 5, 6, 2, 7]),
  (30, [0, 6, 4, 5, 3]),
  (3, [0, 4, 5, 3, 7]),
  (3, [4, 0, 6, 3, 7]),
  (3, [5, 0, 6, 3, 7]),
  (30, [0, 6, 4, 5, 7]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (13, [1, 3, 2, 7, 4]),
  (76, [3, 5, 6, 1, 2]),
  (13, [1, 3, 2, 7, 5]),
  (13, [1, 3, 2, 7, 6]),
  (3, [6, 4, 5, 1, 2]),
  (1, [1, 7, 2, 4, 5]),
  (12, [1, 4, 6, 7, 2]),
  (12, [1, 5, 6, 7, 2]),
  (76, [6, 1, 3, 4, 5]),
  (3, [1, 3, 7, 4, 5]),
  (76, [1, 4, 6, 3, 7]),
  (76, [1, 5, 6, 3, 7]),
  (76, [6, 1, 7, 4, 5]),
  (76, [6, 2, 3, 4, 5]),
  (1, [2, 3, 4, 5, 7]),
  (12, [2, 4, 6, 3, 7]),
  (12, [2, 5, 6, 3, 7]),
  (3, [6, 4, 5, 2, 7]),
  (3, [6, 4, 5, 3, 7])
]
theorem tagsOK233_5 : checkFootprintTags host233 5 tags233_5 = true := by decide +kernel
theorem tagLabelsOK233_5 : checkTagLabels models5 tags233_5 = true := by decide +kernel

def tags233_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (1197, [0, 1, 3, 2, 7, 4]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (1197, [0, 1, 3, 2, 7, 5]),
  (94, [1, 2, 0, 3, 7, 6]),
  (1118, [0, 6, 4, 5, 1, 2]),
  (1101, [0, 1, 7, 2, 4, 5]),
  (1187, [0, 1, 4, 6, 7, 2]),
  (1187, [0, 1, 5, 6, 7, 2]),
  (3298, [0, 6, 1, 3, 4, 5]),
  (1109, [0, 1, 3, 7, 4, 5]),
  (1110, [1, 4, 0, 6, 3, 7]),
  (1110, [1, 5, 0, 6, 3, 7]),
  (3298, [0, 6, 1, 7, 4, 5]),
  (3298, [0, 6, 2, 3, 4, 5]),
  (77, [0, 2, 3, 4, 5, 7]),
  (86, [2, 4, 0, 6, 3, 7]),
  (86, [2, 5, 0, 6, 3, 7]),
  (94, [0, 6, 4, 5, 2, 7]),
  (30, [0, 6, 4, 5, 3, 7]),
  (1108, [3, 6, 4, 5, 1, 2]),
  (13, [1, 3, 2, 7, 4, 5]),
  (1185, [1, 3, 4, 6, 2, 7]),
  (1185, [1, 3, 5, 6, 2, 7]),
  (76, [6, 1, 7, 4, 5, 2]),
  (1108, [1, 6, 4, 5, 3, 7]),
  (76, [6, 2, 3, 4, 5, 7])
]
theorem tagsOK233_6 : checkFootprintTags host233 6 tags233_6 = true := by decide +kernel
theorem tagLabelsOK233_6 : checkTagLabels models6 tags233_6 = true := by decide +kernel

theorem valueTagged233_0 : bTagged0 host233 tags233_4 tags233_5 tags233_6 = 598101163430400000000000 := by decide +kernel
theorem valueTagged233_1 : bTagged1 host233 tags233_4 tags233_5 tags233_6 = 0 := by decide +kernel
theorem valueTagged233_2 : bTagged2 host233 tags233_4 tags233_5 tags233_6 = -129637248672000000000000 := by decide +kernel
theorem valueTagged233_3 : bTagged3 host233 tags233_4 tags233_5 tags233_6 = 0 := by decide +kernel
theorem valueTagged233_4 : bTagged4 host233 tags233_4 tags233_5 tags233_6 = 0 := by decide +kernel
theorem valueTagged233_5 : bTagged5 host233 tags233_4 tags233_5 tags233_6 = 0 := by decide +kernel
theorem valueTagged233_6 : bTagged6 host233 tags233_4 tags233_5 tags233_6 = -3490646930958273149664000 := by decide +kernel
theorem valueTagged233_7 : bTagged7 host233 tags233_4 tags233_5 tags233_6 = 10681034197144133135145600 := by decide +kernel
theorem valueTagged233_8 : bTagged8 host233 tags233_4 tags233_5 tags233_6 = -5725512322052355050313600 := by decide +kernel
theorem valueTagged233_9 : bTagged9 host233 tags233_4 tags233_5 tags233_6 = -3581401211315923596796800 := by decide +kernel
theorem valueTagged233_10 : bTagged10 host233 tags233_4 tags233_5 tags233_6 = 0 := by decide +kernel
theorem valueTagged233_11 : bTagged11 host233 tags233_4 tags233_5 tags233_6 = 808051821175509363072000 := by decide +kernel
theorem valueTagged233_12 : bTagged12 host233 tags233_4 tags233_5 tags233_6 = -2937458235541283889379200 := by decide +kernel
theorem valueTagged233_13 : bTagged13 host233 tags233_4 tags233_5 tags233_6 = 0 := by decide +kernel
theorem valueTagged233_14 : bTagged14 host233 tags233_4 tags233_5 tags233_6 = 0 := by decide +kernel
theorem valueTagged233_15 : bTagged15 host233 tags233_4 tags233_5 tags233_6 = 2545586830358103484339200 := by decide +kernel
theorem valueTagged233_16 : bTagged16 host233 tags233_4 tags233_5 tags233_6 = 166976177994361799193600 := by decide +kernel
theorem valueTagged233_17 : bTagged17 host233 tags233_4 tags233_5 tags233_6 = -757462873041229193694720 := by decide +kernel
theorem valueTagged233_18 : bTagged18 host233 tags233_4 tags233_5 tags233_6 = 2526442801641372423716160 := by decide +kernel
theorem valueTagged233_19 : bTagged19 host233 tags233_4 tags233_5 tags233_6 = -762323463939843853968000 := by decide +kernel
end Erdos23Certificate103R1H8Core
