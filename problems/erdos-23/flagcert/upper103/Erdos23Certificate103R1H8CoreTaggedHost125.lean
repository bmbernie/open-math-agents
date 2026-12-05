import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags125_4 : List (RootTag 8) := [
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
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 6, 5]),
  (13, [0, 5, 7, 1]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (13, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (1, [0, 5, 3, 6]),
  (3, [5, 0, 7, 3]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (3, [5, 0, 7, 4]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 7, 6]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (1, [2, 4, 1, 7]),
  (1, [1, 6, 2, 5]),
  (1, [5, 7, 1, 2]),
  (1, [1, 6, 2, 7]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 6, 5]),
  (12, [1, 5, 7, 3]),
  (3, [1, 3, 6, 7]),
  (1, [1, 6, 4, 5]),
  (1, [5, 7, 1, 4]),
  (1, [1, 6, 4, 7]),
  (12, [1, 5, 7, 6]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (1, [5, 7, 2, 3]),
  (0, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (1, [5, 7, 2, 6]),
  (1, [3, 4, 5, 6]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK125_4 : checkFootprintTags host125 4 tags125_4 = true := by decide +kernel
theorem tagLabelsOK125_4 : checkTagLabels models4 tags125_4 = true := by decide +kernel

def tags125_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (13, [0, 2, 4, 1, 7]),
  (77, [0, 1, 6, 2, 5]),
  (77, [0, 5, 7, 1, 2]),
  (13, [0, 1, 6, 2, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 0, 5, 3, 6]),
  (86, [1, 5, 0, 7, 3]),
  (11, [1, 0, 3, 6, 7]),
  (13, [0, 1, 6, 5, 4]),
  (13, [0, 5, 7, 1, 4]),
  (3, [1, 0, 6, 4, 7]),
  (86, [1, 5, 0, 7, 6]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (3, [0, 2, 5, 3, 6]),
  (13, [0, 5, 7, 2, 3]),
  (1, [0, 2, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6]),
  (86, [2, 5, 0, 7, 4]),
  (3, [2, 0, 4, 6, 7]),
  (13, [0, 5, 7, 2, 6]),
  (12, [0, 3, 4, 5, 6]),
  (76, [5, 3, 4, 0, 7]),
  (1, [3, 4, 0, 6, 7]),
  (3, [5, 0, 7, 3, 6]),
  (3, [5, 0, 7, 4, 6]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (13, [3, 4, 2, 1, 7]),
  (3, [1, 3, 6, 2, 5]),
  (12, [1, 5, 7, 3, 2]),
  (3, [1, 3, 6, 2, 7]),
  (12, [1, 2, 4, 6, 5]),
  (12, [2, 5, 7, 4, 1]),
  (12, [1, 2, 4, 6, 7]),
  (12, [1, 5, 7, 6, 2]),
  (13, [1, 3, 4, 6, 5]),
  (76, [3, 5, 7, 1, 4]),
  (13, [1, 3, 4, 6, 7]),
  (76, [1, 5, 7, 3, 6]),
  (12, [1, 5, 7, 6, 4]),
  (3, [4, 2, 3, 5, 6]),
  (76, [4, 5, 7, 2, 3]),
  (3, [4, 2, 3, 6, 7]),
  (1, [5, 7, 2, 3, 6]),
  (12, [2, 5, 7, 4, 6]),
  (12, [3, 5, 7, 4, 6])
]
theorem tagsOK125_5 : checkFootprintTags host125 5 tags125_5 = true := by decide +kernel
theorem tagLabelsOK125_5 : checkTagLabels models5 tags125_5 = true := by decide +kernel

def tags125_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1109, [0, 1, 3, 6, 2, 5]),
  (1187, [0, 1, 5, 7, 3, 2]),
  (77, [1, 0, 2, 3, 6, 7]),
  (1187, [0, 1, 2, 4, 6, 5]),
  (1187, [0, 2, 5, 7, 4, 1]),
  (86, [1, 2, 0, 4, 6, 7]),
  (1187, [0, 1, 5, 7, 6, 2]),
  (1187, [1, 0, 3, 4, 5, 6]),
  (1196, [3, 5, 0, 1, 7, 4]),
  (77, [1, 3, 4, 0, 6, 7]),
  (1110, [1, 5, 0, 7, 3, 6]),
  (86, [1, 5, 0, 7, 6, 4]),
  (86, [0, 4, 2, 3, 5, 6]),
  (1196, [4, 5, 0, 2, 7, 3]),
  (13, [2, 4, 3, 0, 6, 7]),
  (13, [0, 5, 7, 2, 3, 6]),
  (86, [2, 5, 0, 7, 4, 6]),
  (76, [5, 3, 4, 0, 7, 6]),
  (86, [1, 4, 3, 2, 6, 5]),
  (1185, [3, 4, 5, 7, 2, 1]),
  (86, [1, 4, 3, 2, 6, 7]),
  (76, [1, 5, 7, 3, 6, 2]),
  (1184, [1, 2, 5, 7, 4, 6]),
  (1185, [1, 3, 5, 7, 4, 6]),
  (76, [4, 5, 7, 2, 3, 6])
]
theorem tagsOK125_6 : checkFootprintTags host125 6 tags125_6 = true := by decide +kernel
theorem tagLabelsOK125_6 : checkTagLabels models6 tags125_6 = true := by decide +kernel

theorem valueTagged125_0 : bTagged0 host125 tags125_4 tags125_5 tags125_6 = -9672844158604800000000000 := by decide +kernel
theorem valueTagged125_1 : bTagged1 host125 tags125_4 tags125_5 tags125_6 = 0 := by decide +kernel
theorem valueTagged125_2 : bTagged2 host125 tags125_4 tags125_5 tags125_6 = -700312818144000000000000 := by decide +kernel
theorem valueTagged125_3 : bTagged3 host125 tags125_4 tags125_5 tags125_6 = 0 := by decide +kernel
theorem valueTagged125_4 : bTagged4 host125 tags125_4 tags125_5 tags125_6 = 0 := by decide +kernel
theorem valueTagged125_5 : bTagged5 host125 tags125_4 tags125_5 tags125_6 = 0 := by decide +kernel
theorem valueTagged125_6 : bTagged6 host125 tags125_4 tags125_5 tags125_6 = -1120821513895421867865600 := by decide +kernel
theorem valueTagged125_7 : bTagged7 host125 tags125_4 tags125_5 tags125_6 = -1033144865449234732166400 := by decide +kernel
theorem valueTagged125_8 : bTagged8 host125 tags125_4 tags125_5 tags125_6 = -2628865034528517884404800 := by decide +kernel
theorem valueTagged125_9 : bTagged9 host125 tags125_4 tags125_5 tags125_6 = 14418781522778281051065600 := by decide +kernel
theorem valueTagged125_10 : bTagged10 host125 tags125_4 tags125_5 tags125_6 = -810131531825914840454400 := by decide +kernel
theorem valueTagged125_11 : bTagged11 host125 tags125_4 tags125_5 tags125_6 = 4421447667252608387961600 := by decide +kernel
theorem valueTagged125_12 : bTagged12 host125 tags125_4 tags125_5 tags125_6 = 0 := by decide +kernel
theorem valueTagged125_13 : bTagged13 host125 tags125_4 tags125_5 tags125_6 = 0 := by decide +kernel
theorem valueTagged125_14 : bTagged14 host125 tags125_4 tags125_5 tags125_6 = 0 := by decide +kernel
theorem valueTagged125_15 : bTagged15 host125 tags125_4 tags125_5 tags125_6 = 0 := by decide +kernel
theorem valueTagged125_16 : bTagged16 host125 tags125_4 tags125_5 tags125_6 = -3884690699854493440531200 := by decide +kernel
theorem valueTagged125_17 : bTagged17 host125 tags125_4 tags125_5 tags125_6 = 1931823125307467047707840 := by decide +kernel
theorem valueTagged125_18 : bTagged18 host125 tags125_4 tags125_5 tags125_6 = -120771414637805210675040 := by decide +kernel
theorem valueTagged125_19 : bTagged19 host125 tags125_4 tags125_5 tags125_6 = -858694671655683506166720 := by decide +kernel
end Erdos23Certificate103R1H8Core
