import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags124_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (12, [0, 4, 7, 1]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (13, [2, 4, 7, 0]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (3, [4, 3, 7, 0]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (12, [0, 4, 7, 5]),
  (1, [4, 7, 0, 6]),
  (1, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (3, [4, 2, 7, 1]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (13, [3, 4, 7, 1]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (1, [1, 6, 4, 5]),
  (1, [4, 7, 1, 5]),
  (12, [1, 4, 7, 6]),
  (1, [1, 6, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (11, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (3, [4, 2, 7, 5]),
  (3, [4, 2, 7, 6]),
  (0, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (3, [4, 3, 7, 5]),
  (3, [4, 3, 7, 6]),
  (0, [3, 5, 6, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK124_4 : checkFootprintTags host124 4 tags124_4 = true := by decide +kernel
theorem tagLabelsOK124_4 : checkTagLabels models4 tags124_4 = true := by decide +kernel

def tags124_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (86, [0, 4, 2, 7, 1]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (86, [1, 4, 3, 7, 0]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (13, [0, 1, 6, 5, 4]),
  (76, [0, 4, 7, 1, 5]),
  (76, [1, 4, 7, 0, 6]),
  (13, [0, 1, 6, 5, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (77, [4, 2, 0, 3, 7]),
  (3, [0, 2, 5, 3, 6]),
  (3, [0, 2, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6]),
  (86, [0, 4, 2, 7, 5]),
  (13, [2, 4, 7, 0, 6]),
  (3, [0, 2, 5, 6, 7]),
  (12, [0, 3, 4, 5, 6]),
  (76, [4, 0, 5, 3, 7]),
  (3, [4, 3, 7, 0, 6]),
  (1, [0, 5, 3, 6, 7]),
  (12, [0, 4, 7, 5, 6]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (77, [4, 3, 1, 2, 7]),
  (3, [1, 3, 6, 2, 5]),
  (1, [1, 3, 2, 5, 7]),
  (3, [1, 3, 6, 2, 7]),
  (12, [1, 2, 4, 6, 5]),
  (3, [4, 2, 7, 1, 5]),
  (76, [4, 1, 6, 2, 7]),
  (1, [1, 6, 2, 5, 7]),
  (13, [1, 3, 4, 6, 5]),
  (13, [3, 4, 7, 1, 5]),
  (86, [1, 4, 3, 7, 6]),
  (3, [1, 3, 6, 5, 7]),
  (12, [1, 4, 7, 6, 5]),
  (3, [4, 2, 3, 5, 6]),
  (11, [4, 2, 3, 7, 5]),
  (11, [4, 2, 3, 7, 6]),
  (0, [2, 3, 5, 6, 7]),
  (3, [4, 2, 7, 5, 6]),
  (3, [4, 3, 7, 5, 6])
]
theorem tagsOK124_5 : checkFootprintTags host124 5 tags124_5 = true := by decide +kernel
theorem tagLabelsOK124_5 : checkTagLabels models5 tags124_5 = true := by decide +kernel

def tags124_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [4, 0, 1, 3, 2, 7]),
  (1109, [0, 1, 3, 6, 2, 5]),
  (77, [0, 1, 3, 2, 5, 7]),
  (77, [1, 0, 2, 3, 6, 7]),
  (1187, [0, 1, 2, 4, 6, 5]),
  (1110, [0, 4, 2, 7, 1, 5]),
  (1196, [1, 4, 2, 0, 7, 6]),
  (77, [0, 1, 6, 2, 5, 7]),
  (1187, [1, 0, 3, 4, 5, 6]),
  (1196, [0, 4, 3, 1, 7, 5]),
  (1110, [1, 4, 3, 7, 0, 6]),
  (77, [1, 0, 5, 3, 6, 7]),
  (1185, [0, 1, 4, 7, 6, 5]),
  (86, [0, 4, 2, 3, 5, 6]),
  (1110, [4, 0, 2, 5, 3, 7]),
  (77, [4, 2, 0, 3, 7, 6]),
  (3, [0, 2, 5, 3, 6, 7]),
  (86, [0, 4, 2, 7, 5, 6]),
  (76, [4, 0, 5, 3, 7, 6]),
  (86, [1, 4, 3, 2, 6, 5]),
  (77, [4, 3, 1, 2, 7, 5]),
  (1110, [4, 1, 3, 6, 2, 7]),
  (3, [1, 3, 6, 2, 5, 7]),
  (76, [4, 1, 6, 2, 7, 5]),
  (86, [1, 4, 3, 7, 6, 5]),
  (11, [4, 2, 3, 7, 5, 6])
]
theorem tagsOK124_6 : checkFootprintTags host124 6 tags124_6 = true := by decide +kernel
theorem tagLabelsOK124_6 : checkTagLabels models6 tags124_6 = true := by decide +kernel

theorem valueTagged124_0 : bTagged0 host124 tags124_4 tags124_5 tags124_6 = -7414296350284800000000000 := by decide +kernel
theorem valueTagged124_1 : bTagged1 host124 tags124_4 tags124_5 tags124_6 = -46205042688000000000000 := by decide +kernel
theorem valueTagged124_2 : bTagged2 host124 tags124_4 tags124_5 tags124_6 = 452896945536000000000000 := by decide +kernel
theorem valueTagged124_3 : bTagged3 host124 tags124_4 tags124_5 tags124_6 = 0 := by decide +kernel
theorem valueTagged124_4 : bTagged4 host124 tags124_4 tags124_5 tags124_6 = 0 := by decide +kernel
theorem valueTagged124_5 : bTagged5 host124 tags124_4 tags124_5 tags124_6 = 3528314275936724969203200 := by decide +kernel
theorem valueTagged124_6 : bTagged6 host124 tags124_4 tags124_5 tags124_6 = -9446642337009345980774400 := by decide +kernel
theorem valueTagged124_7 : bTagged7 host124 tags124_4 tags124_5 tags124_6 = -2589679560959080157260800 := by decide +kernel
theorem valueTagged124_8 : bTagged8 host124 tags124_4 tags124_5 tags124_6 = 5435662244104442545214400 := by decide +kernel
theorem valueTagged124_9 : bTagged9 host124 tags124_4 tags124_5 tags124_6 = -1704557301603700707532800 := by decide +kernel
theorem valueTagged124_10 : bTagged10 host124 tags124_4 tags124_5 tags124_6 = -2042364539390341796582400 := by decide +kernel
theorem valueTagged124_11 : bTagged11 host124 tags124_4 tags124_5 tags124_6 = 2138910916710789759916800 := by decide +kernel
theorem valueTagged124_12 : bTagged12 host124 tags124_4 tags124_5 tags124_6 = 0 := by decide +kernel
theorem valueTagged124_13 : bTagged13 host124 tags124_4 tags124_5 tags124_6 = 0 := by decide +kernel
theorem valueTagged124_14 : bTagged14 host124 tags124_4 tags124_5 tags124_6 = 0 := by decide +kernel
theorem valueTagged124_15 : bTagged15 host124 tags124_4 tags124_5 tags124_6 = 0 := by decide +kernel
theorem valueTagged124_16 : bTagged16 host124 tags124_4 tags124_5 tags124_6 = 9461004987477797825702400 := by decide +kernel
theorem valueTagged124_17 : bTagged17 host124 tags124_4 tags124_5 tags124_6 = 2074526685054106055827200 := by decide +kernel
theorem valueTagged124_18 : bTagged18 host124 tags124_4 tags124_5 tags124_6 = -205108685727318047672640 := by decide +kernel
theorem valueTagged124_19 : bTagged19 host124 tags124_4 tags124_5 tags124_6 = 299313282518070818038080 := by decide +kernel
end Erdos23Certificate103R1H8Core
