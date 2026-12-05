import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags149_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (13, [1, 5, 7, 0]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [2, 5, 7, 0]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (1, [0, 6, 3, 5]),
  (1, [5, 7, 0, 3]),
  (1, [0, 6, 3, 7]),
  (1, [0, 6, 4, 5]),
  (1, [5, 7, 0, 4]),
  (1, [0, 6, 4, 7]),
  (12, [0, 5, 7, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (3, [5, 1, 7, 4]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 7, 6]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (3, [5, 2, 7, 3]),
  (0, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (13, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 2, 7, 6]),
  (1, [3, 4, 5, 6]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK149_4 : checkFootprintTags host149 4 tags149_4 = true := by decide +kernel
theorem tagLabelsOK149_4 : checkTagLabels models4 tags149_4 = true := by decide +kernel

def tags149_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [5, 0, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 0, 6, 3, 5]),
  (77, [1, 5, 7, 0, 3]),
  (13, [0, 1, 3, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (13, [1, 5, 7, 0, 4]),
  (3, [0, 1, 6, 4, 7]),
  (86, [0, 5, 1, 7, 6]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 2, 5, 6, 3]),
  (13, [2, 5, 7, 0, 3]),
  (3, [0, 2, 6, 3, 7]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 5, 7, 0, 4]),
  (13, [0, 2, 4, 6, 7]),
  (86, [0, 5, 2, 7, 6]),
  (12, [0, 3, 4, 6, 5]),
  (12, [3, 5, 7, 4, 0]),
  (12, [0, 3, 4, 6, 7]),
  (12, [0, 5, 7, 6, 3]),
  (12, [0, 5, 7, 6, 4]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 5, 2, 3, 6]),
  (77, [5, 1, 3, 2, 7]),
  (1, [1, 3, 2, 6, 7]),
  (13, [2, 5, 1, 4, 6]),
  (77, [5, 2, 4, 1, 7]),
  (1, [2, 4, 1, 6, 7]),
  (11, [5, 1, 2, 7, 6]),
  (13, [1, 3, 4, 5, 6]),
  (86, [3, 5, 1, 7, 4]),
  (3, [3, 1, 4, 6, 7]),
  (13, [1, 5, 7, 3, 6]),
  (3, [5, 1, 7, 4, 6]),
  (13, [2, 4, 3, 5, 6]),
  (86, [4, 5, 2, 7, 3]),
  (3, [4, 2, 3, 6, 7]),
  (3, [5, 2, 7, 3, 6]),
  (13, [2, 5, 7, 4, 6]),
  (12, [3, 5, 7, 4, 6])
]
theorem tagsOK149_5 : checkFootprintTags host149 5 tags149_5 = true := by decide +kernel
theorem tagLabelsOK149_5 : checkTagLabels models5 tags149_5 = true := by decide +kernel

def tags149_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1197, [0, 1, 5, 2, 3, 6]),
  (1197, [1, 5, 2, 0, 7, 3]),
  (77, [0, 1, 3, 2, 6, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1197, [2, 5, 1, 0, 7, 4]),
  (77, [0, 2, 4, 1, 6, 7]),
  (1182, [0, 5, 1, 2, 7, 6]),
  (1187, [1, 0, 3, 4, 6, 5]),
  (1187, [1, 3, 5, 7, 4, 0]),
  (86, [0, 3, 1, 4, 6, 7]),
  (1187, [1, 0, 5, 7, 6, 3]),
  (86, [0, 5, 1, 7, 6, 4]),
  (1187, [2, 0, 4, 3, 6, 5]),
  (1187, [2, 4, 5, 7, 3, 0]),
  (86, [0, 4, 2, 3, 6, 7]),
  (86, [0, 5, 2, 7, 6, 3]),
  (1187, [2, 0, 5, 7, 6, 4]),
  (1184, [0, 3, 5, 7, 4, 6]),
  (236, [1, 2, 4, 3, 5, 6]),
  (1260, [5, 3, 4, 2, 1, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (77, [5, 1, 3, 2, 7, 6]),
  (77, [5, 2, 4, 1, 7, 6]),
  (86, [3, 5, 1, 7, 4, 6]),
  (86, [4, 5, 2, 7, 3, 6])
]
theorem tagsOK149_6 : checkFootprintTags host149 6 tags149_6 = true := by decide +kernel
theorem tagLabelsOK149_6 : checkTagLabels models6 tags149_6 = true := by decide +kernel

theorem valueTagged149_0 : bTagged0 host149 tags149_4 tags149_5 tags149_6 = -2748033019929600000000000 := by decide +kernel
theorem valueTagged149_1 : bTagged1 host149 tags149_4 tags149_5 tags149_6 = 0 := by decide +kernel
theorem valueTagged149_2 : bTagged2 host149 tags149_4 tags149_5 tags149_6 = 31522889664000000000000 := by decide +kernel
theorem valueTagged149_3 : bTagged3 host149 tags149_4 tags149_5 tags149_6 = 0 := by decide +kernel
theorem valueTagged149_4 : bTagged4 host149 tags149_4 tags149_5 tags149_6 = 0 := by decide +kernel
theorem valueTagged149_5 : bTagged5 host149 tags149_4 tags149_5 tags149_6 = 0 := by decide +kernel
theorem valueTagged149_6 : bTagged6 host149 tags149_4 tags149_5 tags149_6 = 4450198678620865386336000 := by decide +kernel
theorem valueTagged149_7 : bTagged7 host149 tags149_4 tags149_5 tags149_6 = 6083768611266452693395200 := by decide +kernel
theorem valueTagged149_8 : bTagged8 host149 tags149_4 tags149_5 tags149_6 = 0 := by decide +kernel
theorem valueTagged149_9 : bTagged9 host149 tags149_4 tags149_5 tags149_6 = 6912955304204234693184000 := by decide +kernel
theorem valueTagged149_10 : bTagged10 host149 tags149_4 tags149_5 tags149_6 = 0 := by decide +kernel
theorem valueTagged149_11 : bTagged11 host149 tags149_4 tags149_5 tags149_6 = -11752576808984147756183040 := by decide +kernel
theorem valueTagged149_12 : bTagged12 host149 tags149_4 tags149_5 tags149_6 = 0 := by decide +kernel
theorem valueTagged149_13 : bTagged13 host149 tags149_4 tags149_5 tags149_6 = -4890975702286913539200000 := by decide +kernel
theorem valueTagged149_14 : bTagged14 host149 tags149_4 tags149_5 tags149_6 = 0 := by decide +kernel
theorem valueTagged149_15 : bTagged15 host149 tags149_4 tags149_5 tags149_6 = 0 := by decide +kernel
theorem valueTagged149_16 : bTagged16 host149 tags149_4 tags149_5 tags149_6 = 4652900973543451137062400 := by decide +kernel
theorem valueTagged149_17 : bTagged17 host149 tags149_4 tags149_5 tags149_6 = -992742071801215903332480 := by decide +kernel
theorem valueTagged149_18 : bTagged18 host149 tags149_4 tags149_5 tags149_6 = -141070407187375310751360 := by decide +kernel
theorem valueTagged149_19 : bTagged19 host149 tags149_4 tags149_5 tags149_6 = -1664198867912213999301120 := by decide +kernel
end Erdos23Certificate103R1H8Core
