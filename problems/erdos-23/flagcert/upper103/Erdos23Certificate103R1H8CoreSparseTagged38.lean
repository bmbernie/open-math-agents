import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags38_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (13, [0, 1, 7, 2]),
  (11, [0, 1, 3, 4]),
  (11, [0, 1, 3, 5]),
  (13, [0, 1, 6, 3]),
  (13, [0, 1, 7, 3]),
  (11, [0, 1, 4, 5]),
  (13, [0, 1, 6, 4]),
  (13, [0, 1, 7, 4]),
  (13, [0, 1, 6, 5]),
  (13, [0, 1, 7, 5]),
  (11, [1, 0, 6, 7]),
  (11, [0, 2, 3, 4]),
  (11, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (11, [0, 3, 4, 5]),
  (3, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (3, [0, 3, 5, 6]),
  (3, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (0, [1, 2, 3, 4]),
  (0, [1, 2, 3, 5]),
  (1, [1, 6, 2, 3]),
  (1, [1, 7, 2, 3]),
  (0, [1, 2, 4, 5]),
  (1, [1, 6, 2, 4]),
  (1, [1, 7, 2, 4]),
  (1, [1, 6, 2, 5]),
  (1, [1, 7, 2, 5]),
  (3, [1, 6, 7, 2]),
  (0, [1, 3, 4, 5]),
  (1, [1, 6, 3, 4]),
  (1, [1, 7, 3, 4]),
  (1, [1, 6, 3, 5]),
  (1, [1, 7, 3, 5]),
  (3, [1, 6, 7, 3]),
  (1, [1, 6, 4, 5]),
  (1, [1, 7, 4, 5]),
  (3, [1, 6, 7, 4]),
  (3, [1, 6, 7, 5]),
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK38_4 : checkFootprintTags host38 4 tags38_4 = true := by decide +kernel
theorem tagLabelsOK38_4 : checkTagLabels models4 tags38_4 = true := by decide +kernel

def tags38_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (75, [0, 1, 2, 3, 5]),
  (77, [0, 1, 6, 2, 3]),
  (77, [0, 1, 7, 2, 3]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 1, 6, 2, 4]),
  (77, [0, 1, 7, 2, 4]),
  (77, [0, 1, 6, 2, 5]),
  (77, [0, 1, 7, 2, 5]),
  (77, [1, 0, 2, 6, 7]),
  (75, [0, 1, 3, 4, 5]),
  (77, [0, 1, 6, 3, 4]),
  (77, [0, 1, 7, 3, 4]),
  (77, [0, 1, 6, 3, 5]),
  (77, [0, 1, 7, 3, 5]),
  (77, [1, 0, 3, 6, 7]),
  (77, [0, 1, 6, 4, 5]),
  (77, [0, 1, 7, 4, 5]),
  (77, [1, 0, 4, 6, 7]),
  (77, [1, 0, 5, 6, 7]),
  (75, [0, 2, 3, 4, 5]),
  (11, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (11, [0, 2, 3, 5, 6]),
  (11, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (11, [0, 3, 4, 5, 6]),
  (11, [0, 3, 4, 5, 7]),
  (3, [0, 3, 4, 6, 7]),
  (3, [0, 3, 5, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5]),
  (1, [1, 6, 2, 3, 4]),
  (1, [1, 7, 2, 3, 4]),
  (1, [1, 6, 2, 3, 5]),
  (1, [1, 7, 2, 3, 5]),
  (3, [1, 6, 7, 2, 3]),
  (1, [1, 6, 2, 4, 5]),
  (1, [1, 7, 2, 4, 5]),
  (3, [1, 6, 7, 2, 4]),
  (3, [1, 6, 7, 2, 5]),
  (1, [1, 6, 3, 4, 5]),
  (1, [1, 7, 3, 4, 5]),
  (3, [1, 6, 7, 3, 4]),
  (3, [1, 6, 7, 3, 5]),
  (3, [1, 6, 7, 4, 5]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK38_5 : checkFootprintTags host38 5 tags38_5 = true := by decide +kernel
theorem tagLabelsOK38_5 : checkTagLabels models5 tags38_5 = true := by decide +kernel

def tags38_6 : List (RootTag 8) := [
  (1099, [0, 1, 2, 3, 4, 5]),
  (1101, [0, 1, 6, 2, 3, 4]),
  (1101, [0, 1, 7, 2, 3, 4]),
  (1101, [0, 1, 6, 2, 3, 5]),
  (1101, [0, 1, 7, 2, 3, 5]),
  (1109, [0, 1, 6, 7, 2, 3]),
  (1101, [0, 1, 6, 2, 4, 5]),
  (1101, [0, 1, 7, 2, 4, 5]),
  (1109, [0, 1, 6, 7, 2, 4]),
  (1109, [0, 1, 6, 7, 2, 5]),
  (1101, [0, 1, 6, 3, 4, 5]),
  (1101, [0, 1, 7, 3, 4, 5]),
  (1109, [0, 1, 6, 7, 3, 4]),
  (1109, [0, 1, 6, 7, 3, 5]),
  (1109, [0, 1, 6, 7, 4, 5]),
  (75, [0, 2, 3, 4, 5, 6]),
  (75, [0, 2, 3, 4, 5, 7]),
  (11, [0, 2, 3, 4, 6, 7]),
  (11, [0, 2, 3, 5, 6, 7]),
  (11, [0, 2, 4, 5, 6, 7]),
  (11, [0, 3, 4, 5, 6, 7]),
  (1, [1, 6, 2, 3, 4, 5]),
  (1, [1, 7, 2, 3, 4, 5]),
  (3, [1, 6, 7, 2, 3, 4]),
  (3, [1, 6, 7, 2, 3, 5]),
  (3, [1, 6, 7, 2, 4, 5]),
  (3, [1, 6, 7, 3, 4, 5]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK38_6 : checkFootprintTags host38 6 tags38_6 = true := by decide +kernel
theorem tagLabelsOK38_6 : checkTagLabels models6 tags38_6 = true := by decide +kernel

theorem valueTagged38_0 : bTagged0 host38 tags38_4 tags38_5 tags38_6 = -4807273714790400000000000 := by decide +kernel
theorem valueTagged38_2 : bTagged2 host38 tags38_4 tags38_5 tags38_6 = 2508816978720000000000000 := by decide +kernel
theorem valueTagged38_3 : bTagged3 host38 tags38_4 tags38_5 tags38_6 = 0 := by decide +kernel
theorem valueTagged38_5 : bTagged5 host38 tags38_4 tags38_5 tags38_6 = 5609048912926805566771200 := by decide +kernel
theorem valueTagged38_6 : bTagged6 host38 tags38_4 tags38_5 tags38_6 = 0 := by decide +kernel
theorem valueTagged38_7 : bTagged7 host38 tags38_4 tags38_5 tags38_6 = -7087939989092352033408000 := by decide +kernel
theorem valueTagged38_8 : bTagged8 host38 tags38_4 tags38_5 tags38_6 = -3952387874710245774067200 := by decide +kernel
theorem valueTagged38_9 : bTagged9 host38 tags38_4 tags38_5 tags38_6 = 0 := by decide +kernel
theorem valueTagged38_10 : bTagged10 host38 tags38_4 tags38_5 tags38_6 = 0 := by decide +kernel
theorem valueTagged38_11 : bTagged11 host38 tags38_4 tags38_5 tags38_6 = 0 := by decide +kernel
theorem valueTagged38_12 : bTagged12 host38 tags38_4 tags38_5 tags38_6 = 0 := by decide +kernel
theorem valueTagged38_13 : bTagged13 host38 tags38_4 tags38_5 tags38_6 = 0 := by decide +kernel
theorem valueTagged38_14 : bTagged14 host38 tags38_4 tags38_5 tags38_6 = 1254534383421514421280000 := by decide +kernel
theorem valueTagged38_15 : bTagged15 host38 tags38_4 tags38_5 tags38_6 = 0 := by decide +kernel
theorem valueTagged38_16 : bTagged16 host38 tags38_4 tags38_5 tags38_6 = -608535724608000000000000 := by decide +kernel
theorem valueTagged38_17 : bTagged17 host38 tags38_4 tags38_5 tags38_6 = 3297721719874009131187200 := by decide +kernel
theorem valueTagged38_18 : bTagged18 host38 tags38_4 tags38_5 tags38_6 = 3180418671827378243088000 := by decide +kernel
theorem valueTagged38_19 : bTagged19 host38 tags38_4 tags38_5 tags38_6 = -2712182738222308543111680 := by decide +kernel
end Erdos23Certificate103R1H8Core
